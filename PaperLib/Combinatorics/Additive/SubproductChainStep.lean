module

public import PaperLib.Combinatorics.Additive.Kneser
public import PaperLib.Combinatorics.Additive.TupleSubproduct

/-!
# Chain-Singleton Absorption for Tuple Subproducts

This module develops the descending-chain `DescChain` API and proves the key inductive
`P_prod` enlargement step `Finset.mulTuplePsi_chain_step_Pprod` (additively
`Finset.addTuplePsi_chain_step_Pprod`) used by `PaperLib.Combinatorics.Additive.SubproductChain`.

## Main declarations

- `Finset.DescChain`: descending-inclusion chain predicate `C.Pairwise (fun A B ↦ B ⊆ A)`.
- `Finset.descChain_sublist`, `Finset.descChain_map_image`, `Finset.descChain_append_singleton`,
  `Finset.descChain_replace_insert`: structural lemmas for descending chains.
- `Finset.mulTuplePsi_chain_step_Pprod`, `Finset.addTuplePsi_chain_step_Pprod`: inductive
  enlargement step producing a disjoint coset-aligned product `P_prod`.
-/

@[expose] public section

open scoped Finset Pointwise

namespace Finset

section SubproductChainStep

variable {G : Type*} [CommGroup G] [DecidableEq G]

private lemma filter_or_perm {α : Type*} (xs : List α) (p q : α → Bool)
    (hdisj : ∀ x ∈ xs, ¬(p x = true ∧ q x = true)) :
    (xs.filter p ++ xs.filter q).Perm (xs.filter fun x ↦ p x || q x) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hdisj' : ∀ y ∈ xs, ¬(p y = true ∧ q y = true) :=
      fun y hy ↦ hdisj y (List.mem_cons_of_mem x hy)
    have hx := hdisj x List.mem_cons_self
    cases hp : p x <;> cases hq : q x
    · simpa [hp, hq] using ih hdisj'
    · simp only [hp, hq, Bool.false_or, List.filter_cons_of_neg, List.filter_cons_of_pos,
        not_false_eq_true, reduceCtorEq]
      exact List.perm_middle.trans ((ih hdisj').cons x)
    · simp only [hp, hq, Bool.true_or, List.filter_cons_of_pos, List.filter_cons_of_neg,
        not_false_eq_true, reduceCtorEq, List.cons_append]
      exact (ih hdisj').cons x
    · exact absurd ⟨hp, hq⟩ hx

private lemma flatMap_filter_perm {α β : Type*} [DecidableEq β] (xs : List α) (f : α → β)
    {E : List β} (hnd : E.Nodup) :
    (E.flatMap fun b ↦ xs.filter fun x ↦ decide (f x = b)).Perm
      (xs.filter fun x ↦ decide (f x ∈ E)) := by
  induction E with
  | nil => simp
  | cons b E ih =>
    obtain ⟨hb, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.flatMap_cons]
    refine ((ih hnd').append_left _).trans ?_
    refine (filter_or_perm xs _ _ ?_).trans ?_
    · intro x _
      simp only [decide_eq_true_eq]
      rintro ⟨rfl, hmem⟩
      exact hb hmem
    · have heq : (fun x ↦ decide (f x = b) || decide (f x ∈ E)) =
          (fun x ↦ decide (f x ∈ b :: E)) := by
        ext x
        simp [List.mem_cons]
      rw [heq]

private lemma flatMap_pair_append_perm {α : Type*} (xs : List (List α × List α)) :
    (xs.flatMap fun p ↦ p.1 ++ p.2).Perm (xs.flatMap Prod.fst ++ xs.flatMap Prod.snd) := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    simp only [List.flatMap_cons, List.append_assoc]
    refine ((ih.append_left p.2).append_left p.1).trans ?_
    refine List.Perm.append_left p.1 ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _

private lemma list_sum_ite_eq_one {α : Type*} [DecidableEq α] :
    ∀ {xs : List α}, xs.Nodup → ∀ {a : α}, a ∈ xs →
      (xs.map fun c ↦ if c = a then 1 else 0).sum = 1
  | [], _, _, ha => absurd ha List.not_mem_nil
  | c :: cs, hnd, a, ha => by
    obtain ⟨hc, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · have h0 : (cs.map fun d ↦ if d = a then 1 else 0).sum = 0 := by
        rw [List.sum_eq_zero_iff]
        intro v hv
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hv
        simp [show d ≠ a from fun h ↦ hc (h ▸ hd)]
      simp [h0]
    · simp [show c ≠ a from fun h ↦ hc (h ▸ hmem), list_sum_ite_eq_one hnd' hmem]

private lemma list_flatMap_ite_singleton {α β : Type*} [DecidableEq α] :
    ∀ {xs : List α}, xs.Nodup → ∀ {a : α}, a ∈ xs → ∀ (y : β),
      (xs.flatMap fun c ↦ if c = a then [y] else []).Perm [y]
  | [], _, _, ha, _ => absurd ha List.not_mem_nil
  | c :: cs, hnd, a, ha, y => by
    obtain ⟨hc, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.flatMap_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · have hnil : (cs.flatMap fun d ↦ if d = a then [y] else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro d hd
        simp [show d ≠ a from fun h ↦ hc (h ▸ hd)]
      simp [hnil]
    · simp [show c ≠ a from fun h ↦ hc (h ▸ hmem), list_flatMap_ite_singleton hnd' hmem y]

@[to_additive]
private lemma list_prod_ite_eq {α M : Type*} [DecidableEq α] [CommMonoid M] :
    ∀ {xs : List α}, xs.Nodup → ∀ {a : α}, a ∈ xs → ∀ (y : M),
      (xs.map fun c ↦ if c = a then y else 1).prod = y
  | [], _, _, ha, _ => absurd ha List.not_mem_nil
  | c :: cs, hnd, a, ha, y => by
    obtain ⟨hc, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · have hone : (cs.map fun d ↦ if d = a then y else 1).prod = 1 := by
        apply List.prod_eq_one
        intro v hv
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hv
        simp [show d ≠ a from fun h ↦ hc (h ▸ hd)]
      simp [hone]
    · simp [show c ≠ a from fun h ↦ hc (h ▸ hmem), list_prod_ite_eq hnd' hmem y]

/-- Descending-inclusion chain property for a list of finsets. -/
def DescChain {α : Type*} (C : List (Finset α)) : Prop :=
  C.Pairwise (fun A B ↦ B ⊆ A)

lemma descChain_sublist {α : Type*} {C₁ C₂ : List (Finset α)} (hsub : C₁.Sublist C₂)
    (hC : DescChain C₂) : DescChain C₁ :=
  hC.sublist hsub

private lemma descChain_map_inter {α : Type*} [DecidableEq α] {C : List (Finset α)}
    (hC : DescChain C) (c : Finset α) : DescChain (C.map (· ∩ c)) :=
  hC.map (· ∩ c) fun _ _ hBA ↦ Finset.inter_subset_inter_right hBA

lemma descChain_map_image {α β : Type*} [DecidableEq β] (f : α → β)
    {C : List (Finset α)} (hC : DescChain C) : DescChain (C.map (Finset.image f)) :=
  hC.map (Finset.image f) fun _ _ hBA ↦ Finset.image_subset_image hBA

lemma descChain_append_singleton {α : Type*} {C : List (Finset α)} (hC : DescChain C)
    {x : α} (hx : ∀ A ∈ C, x ∈ A) : DescChain (C ++ [{x}]) := by
  rw [DescChain, List.pairwise_append]
  refine ⟨hC, List.pairwise_singleton _ _, fun A hA B hB ↦ ?_⟩
  obtain rfl := List.mem_singleton.mp hB
  exact Finset.singleton_subset_iff.mpr (hx A hA)

lemma descChain_replace_insert {α : Type*} [DecidableEq α]
    {C_pre C_post : List (Finset α)} {A_p : Finset α} {x : α}
    (hC : DescChain (C_pre ++ A_p :: C_post)) (hpre : ∀ A ∈ C_pre, x ∈ A) :
    DescChain (C_pre ++ insert x A_p :: C_post) := by
  rw [DescChain, List.pairwise_append] at hC ⊢
  obtain ⟨h1, h2, h12⟩ := hC
  refine ⟨h1, ?_, ?_⟩
  · rw [List.pairwise_cons] at h2 ⊢
    exact ⟨fun B hB ↦ (h2.1 B hB).trans (Finset.subset_insert x A_p), h2.2⟩
  · intro A hA B hB
    rcases List.mem_cons.mp hB with rfl | hB'
    · exact Finset.insert_subset_iff.mpr ⟨hpre A hA, h12 A hA A_p List.mem_cons_self⟩
    · exact h12 A hA B (List.mem_cons_of_mem A_p hB')

private lemma sum_min_le_add_one {α : Type*} [DecidableEq α] (s : Finset α)
    (f g : α → ℕ) (r : ℕ) (q₀ : α) (hle : ∀ q, f q ≤ g q + if q = q₀ then 1 else 0) :
    ∑ q ∈ s, min r (f q) ≤ (∑ q ∈ s, min r (g q)) + 1 := by
  by_cases hq₀ : q₀ ∈ s
  · have hrest : ∑ q ∈ s.erase q₀, min r (f q) ≤ ∑ q ∈ s.erase q₀, min r (g q) := by
      refine Finset.sum_le_sum fun q hq ↦ ?_
      have hne : q ≠ q₀ := (Finset.mem_erase.mp hq).1
      have := hle q
      simp [hne] at this
      omega
    have h0 : min r (f q₀) ≤ min r (g q₀) + 1 := by
      have := hle q₀
      simp at this
      omega
    rw [← Finset.add_sum_erase s (fun q ↦ min r (f q)) hq₀,
      ← Finset.add_sum_erase s (fun q ↦ min r (g q)) hq₀]
    omega
  · refine (Finset.sum_le_sum fun q hq ↦ ?_).trans (Nat.le_succ _)
    have hne : q ≠ q₀ := fun h ↦ hq₀ (h ▸ hq)
    have := hle q
    simp [hne] at this
    omega

lemma list_sublist_perm_of_append_cons {α : Type*} (C_pre C_post : List α)
    (A_p x : α) (S_rem' : List α) :
    (C_pre ++ A_p :: C_post ++ x :: S_rem').Perm
      (A_p :: x :: (C_pre ++ C_post ++ S_rem')) := by
  have h1 : (C_pre ++ A_p :: C_post).Perm (A_p :: (C_pre ++ C_post)) := List.perm_middle
  have h2 : (A_p :: (C_pre ++ C_post) ++ x :: S_rem').Perm
      (A_p :: (x :: (C_pre ++ C_post ++ S_rem'))) := by
    rw [List.cons_append]
    exact List.Perm.cons A_p List.perm_middle
  exact (h1.append_right _).trans h2

@[to_additive]
private lemma list_prod_flatMap {α β : Type*} [CommMonoid β] (xs : List α) (f : α → List β) :
    (xs.flatMap f).prod = (xs.map fun x ↦ (f x).prod).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.prod_append, ih]

private lemma list_forall₂_append {α β : Type*} {r : α → β → Prop} {l₁ l₂ : List α}
    {m₁ m₂ : List β} (h1 : List.Forall₂ r l₁ m₁) (h2 : List.Forall₂ r l₂ m₂) :
    List.Forall₂ r (l₁ ++ l₂) (m₁ ++ m₂) := by
  induction h1 with
  | nil => simpa using h2
  | cons a _ ih => exact .cons a ih

universe u

@[to_additive]
lemma mulTuplePsi_chain_step_Pprod :
    ∀ {m : ℕ} {G : Type u} [CommGroup G] [DecidableEq G]
      (C_pre C_post : List (Finset G)) (A_p : Finset G) (x : G) (S_rem' : List G)
      (X' K : Finset G) (H_K : Subgroup G),
      (∀ r < m + 2, 1 ≤ r →
        ∀ {Q : Type u} [CommGroup Q] [DecidableEq Q] (C₀ : List (Finset Q)) (S₀ : List Q),
          (∀ A ∈ C₀, A.Nonempty) → DescChain C₀ → C₀.length ≤ r →
          r ≤ (C₀ ++ S₀.map fun x ↦ ({x} : Finset Q)).length →
          let L₀ := C₀ ++ S₀.map fun x ↦ ({x} : Finset Q)
          let X₀ := Finset.tupleProd L₀ r
          Finset.mulTuplePsi L₀ r X₀.mulStabilizer ≤ #X₀ + (r - 1) * #X₀.mulStabilizer) →
      let C := C_pre ++ A_p :: C_post
      let C' := C_pre ++ insert x A_p :: C_post
      let L := C ++ (x :: S_rem').map fun s ↦ ({s} : Finset G)
      let L' := C' ++ S_rem'.map fun s ↦ ({s} : Finset G)
      let X := Finset.tupleProd L (m + 2)
      (∀ A ∈ C, A.Nonempty) → DescChain C → C.length ≤ m + 2 →
      m + 2 ≤ L.length → #X.mulStabilizer = 1 →
      (∀ g, g ∈ K ↔ g ∈ H_K) → 1 < #K →
      Finset.tupleProd L' (m + 2) ⊆ X' → X' ⊆ X → X' * K = X' →
      Finset.mulTuplePsi L' (m + 2) K ≤ #X' + (m + 1) * #K →
      ∃ P_prod : Finset G, P_prod.Nonempty ∧ Disjoint X' P_prod ∧ P_prod ⊆ X ∧
        P_prod.mulStabilizer ⊆ K ∧
        Finset.mulTuplePsi L' (m + 2) P_prod.mulStabilizer ≤
          #(X' ∪ P_prod) + (m + 1) * #P_prod.mulStabilizer := by
  intro m G _ _ C_pre C_post A_p x S_rem' X' K H_K hIH_k C C' L L' X
    hC_ne hC_chain hC_len hm_len htriv hK hK_gt hX'₀ hX'sub hX'K h_inv
  have h1K : (1 : G) ∈ K := (hK 1).mpr H_K.one_mem
  have hmulK : ∀ a ∈ K, ∀ b ∈ K, a * b ∈ K :=
    fun a ha b hb ↦ (hK _).mpr (H_K.mul_mem ((hK a).mp ha) ((hK b).mp hb))
  have hinvK : ∀ a ∈ K, a⁻¹ ∈ K := fun a ha ↦ (hK _).mpr (H_K.inv_mem ((hK a).mp ha))
  set C_other := C_pre ++ C_post
  set R := C_other ++ S_rem'.map fun s ↦ ({s} : Finset G)
  have hL_perm : L.Perm (A_p :: ({x} : Finset G) :: R) := by
    simpa [L, C, R, C_other, List.map_cons, List.map_append] using
      list_sublist_perm_of_append_cons C_pre C_post A_p ({x} : Finset G)
        (S_rem'.map fun s ↦ ({s} : Finset G))
  have hL'_perm : L'.Perm (insert x A_p :: R) := List.perm_middle.append_right _
  have hX_ne : X.Nonempty := by
    obtain ⟨S, hSL, hSlen, hSne⟩ : ∃ S : List (Finset G),
        S.Sublist L ∧ S.length = m + 2 ∧ S.prod.Nonempty := by
      refine ⟨L.take (m + 2), List.take_sublist _ _, List.length_take_of_le hm_len, ?_⟩
      refine Finset.list_prod_nonempty fun B hB ↦ ?_
      have hBL : B ∈ L := (List.take_sublist _ _).subset hB
      simp only [L, List.mem_append, List.mem_map] at hBL
      rcases hBL with hBC | ⟨s, _, rfl⟩
      · exact hC_ne B hBC
      · exact Finset.singleton_nonempty s
    obtain ⟨g, hg⟩ := hSne
    exact ⟨g, Finset.mem_tupleProd_iff.mpr ⟨S, hSL, hSlen, hg⟩⟩
  have hX'_ne : X' ≠ X := by
    rintro rfl
    have hsub : K ⊆ X.mulStabilizer := by
      intro k hk
      rw [Finset.mem_mulStabilizer_iff hX_ne]
      refine Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) (by rw [Finset.card_smul_finset])
      obtain ⟨y, hy, rfl⟩ := Finset.mem_smul_finset.mp hw
      rw [smul_eq_mul, mul_comm]
      exact hX'K ▸ Finset.mul_mem_mul hy hk
    have hcard_le := Finset.card_le_card hsub
    omega
  have hex_z₀ : ∃ z₀ ∈ X, z₀ ∉ X' := by
    by_contra hnone
    push Not at hnone
    exact hX'_ne (Finset.Subset.antisymm hX'sub hnone)
  obtain ⟨z₀, hz₀_X, hz₀_not⟩ := hex_z₀
  have hz₀_prod : z₀ ∈ A_p * ({x} * Finset.tupleProd R m) := by
    have hz₀' := hz₀_X
    dsimp only [X] at hz₀'
    rw [Finset.tupleProd_perm hL_perm (m + 2), Finset.tupleProd_cons_singleton_succ] at hz₀'
    rcases Finset.mem_union.mp hz₀' with hz_in | hz_L'
    · exact hz_in
    · rw [← Finset.tupleProd_perm hL'_perm (m + 2)] at hz_L'
      exact absurd (hX'₀ hz_L') hz₀_not
  obtain ⟨z, a_p, pairs, S_used, hzK, hz_not, ha_p, hw_sub, hmem, hSu_sub, hlen, hz_eq,
    hnu_a, hnu_x, hmax_e⟩ :=
    Finset.exists_maximal_mul_witness h1K hmulK hinvK hL'_perm hX'₀ hX'K hz₀_prod hz₀_not
  set ca := a_p • K
  set cx := x • K
  set U : Finset (Finset G) :=
    insert ca ((pairs.map fun p ↦ p.2 • K).toFinset ∪ (S_used.map fun s ↦ s • K).toFinset)
  set U_list := U.toList
  have hU_nd : U_list.Nodup := Finset.nodup_toList U
  have hca_U : ca ∈ U := Finset.mem_insert_self _ _
  have hU_ne : U_list ≠ [] := by
    rintro hnil
    have : ca ∈ U_list := Finset.mem_toList.mpr hca_U
    rw [hnil] at this
    exact List.not_mem_nil this
  let pairs_c (c : Finset G) : List (Finset G × G) :=
    pairs.filter fun p ↦ decide (p.2 • K = c)
  let hsplit (c : Finset G) := List.sublist_append_iff.mp
    (((List.filter_sublist : (pairs_c c).Sublist pairs).map Prod.fst).trans hw_sub)
  let W_pre (c : Finset G) : List (Finset G) := (hsplit c).choose
  let W_post (c : Finset G) : List (Finset G) := (hsplit c).choose_spec.choose
  have hW_spec (c : Finset G) :
      (pairs_c c).map Prod.fst = W_pre c ++ W_post c ∧
        (W_pre c).Sublist C_pre ∧ (W_post c).Sublist C_post :=
    (hsplit c).choose_spec.choose_spec
  let C_c (c : Finset G) : List (Finset G) :=
    if c = ca then W_pre c ++ A_p :: W_post c else (pairs_c c).map Prod.fst
  let C'_c (c : Finset G) : List (Finset G) :=
    if c = ca then W_pre c ++ insert x A_p :: W_post c else (pairs_c c).map Prod.fst
  let S_c (c : Finset G) : List G := S_rem'.filter fun s ↦ decide (s • K = c)
  let n_c (c : Finset G) : ℕ :=
    (if c = ca then 1 else 0) + (pairs_c c).length +
      (S_used.filter fun s ↦ decide (s • K = c)).length
  let Z_c (c : Finset G) : Finset G :=
    Finset.tupleProd ((C_c c).map (· ∩ c) ++ (S_c c).map fun s ↦ ({s} : Finset G)) (n_c c)
  set P_prod : Finset G := ({x} : Finset G) * (U_list.map Z_c).prod
  have hCc_sub : ∀ c, (C_c c).Sublist C := by
    intro c
    obtain ⟨hW_eq, hpre, hpost⟩ := hW_spec c
    dsimp only [C_c]
    split_ifs
    · exact hpre.append (hpost.cons_cons A_p)
    · rw [hW_eq]
      exact hpre.append (hpost.cons A_p)
  have hCc'_sub : ∀ c, (C'_c c).Sublist C' := by
    intro c
    obtain ⟨hW_eq, hpre, hpost⟩ := hW_spec c
    dsimp only [C'_c]
    split_ifs
    · exact hpre.append (hpost.cons_cons (insert x A_p))
    · rw [hW_eq]
      exact hpre.append (hpost.cons (insert x A_p))
  have hCc_perm :
      ∀ c, (C_c c).Perm ((if c = ca then [A_p] else []) ++ (pairs_c c).map Prod.fst) := by
    intro c
    obtain ⟨hW_eq, _, _⟩ := hW_spec c
    dsimp only [C_c]
    split_ifs
    · rw [hW_eq]
      exact List.perm_middle
    · simp [hW_eq]
  have hn_sum : (U_list.map n_c).sum = m + 1 := by
    have h1 : (U_list.map fun c ↦ if c = ca then 1 else 0).sum = 1 :=
      list_sum_ite_eq_one hU_nd (Finset.mem_toList.mpr hca_U)
    have h2 : (U_list.map fun c ↦ (pairs_c c).length).sum = pairs.length := by
      have hperm := flatMap_filter_perm pairs (fun p ↦ p.2 • K) hU_nd
      have hfilt : (pairs.filter fun p ↦ decide (p.2 • K ∈ U_list)) = pairs := by
        rw [List.filter_eq_self]
        intro p hp
        refine decide_eq_true (Finset.mem_toList.mpr ?_)
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _
          (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)))
      rw [hfilt] at hperm
      have hlen_eq := hperm.length_eq
      rwa [List.length_flatMap] at hlen_eq
    have h3 : (U_list.map fun c ↦ (S_used.filter fun s ↦ decide (s • K = c)).length).sum =
        S_used.length := by
      have hperm := flatMap_filter_perm S_used (fun s ↦ s • K) hU_nd
      have hfilt : (S_used.filter fun s ↦ decide (s • K ∈ U_list)) = S_used := by
        rw [List.filter_eq_self]
        intro s hs
        refine decide_eq_true (Finset.mem_toList.mpr ?_)
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (List.mem_toFinset.mpr (List.mem_map.mpr ⟨s, hs, rfl⟩)))
      rw [hfilt] at hperm
      have hlen_eq := hperm.length_eq
      rwa [List.length_flatMap] at hlen_eq
    have hsum_split : (U_list.map n_c).sum =
        (U_list.map fun c ↦ if c = ca then 1 else 0).sum +
          (U_list.map fun c ↦ (pairs_c c).length).sum +
          (U_list.map fun c ↦ (S_used.filter fun s ↦ decide (s • K = c)).length).sum := by
      simp only [n_c, List.sum_map_add]
    rw [hsum_split, h1, h2, h3]
    omega
  have hn_pos : ∀ c ∈ U_list, 1 ≤ n_c c := by
    intro c hc
    have hcU := Finset.mem_toList.mp hc
    rcases Finset.mem_insert.mp hcU with rfl | hrest
    · simp only [n_c, ite_true]; omega
    · rcases Finset.mem_union.mp hrest with hp | hs
      · obtain ⟨p, hp_mem, hp_eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
        have hpos : 0 < (pairs_c c).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hp_mem, decide_eq_true hp_eq⟩)
        simp only [n_c]; omega
      · obtain ⟨s, hs_mem, hs_eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
        have hpos : 0 < (S_used.filter fun t ↦ decide (t • K = c)).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hs_mem, decide_eq_true hs_eq⟩)
        simp only [n_c]; omega
  have hZ_ne : ∀ c ∈ U_list, (Z_c c).Nonempty := by
    intro c _
    have hlen_c : n_c c ≤ ((C_c c).map (· ∩ c) ++ (S_c c).map fun s ↦ ({s} : Finset G)).length := by
      have hlen_perm := (hCc_perm c).length_eq
      have hSc_len : (S_used.filter fun s ↦ decide (s • K = c)).length ≤ (S_c c).length :=
        (hSu_sub.filter _).length_le
      simp only [List.length_append, List.length_map] at hlen_perm ⊢
      rw [hlen_perm]
      simp only [n_c]
      split_ifs <;> simp at hlen_perm ⊢ <;> omega
    set M_c := (C_c c).map (· ∩ c) ++ (S_c c).map fun s ↦ ({s} : Finset G)
    have hM_ne : ∀ B ∈ M_c, B.Nonempty := by
      intro B hB
      simp only [M_c, List.mem_append, List.mem_map] at hB
      rcases hB with ⟨A, hA, rfl⟩ | ⟨s, hs, rfl⟩
      · have hA' := (hCc_perm c).subset hA
        rcases List.mem_append.mp hA' with hA1 | hA2
        · split_ifs at hA1 with hca
          · obtain rfl := List.mem_singleton.mp hA1
            rw [hca]
            exact ⟨a_p, Finset.mem_inter.mpr ⟨ha_p, Finset.mem_smul_finset.mpr ⟨1, h1K, mul_one _⟩⟩⟩
          · exact absurd hA1 List.not_mem_nil
        · obtain ⟨p, hp_mem, rfl⟩ := List.mem_map.mp hA2
          obtain ⟨hp_pairs, hpc⟩ := List.mem_filter.mp hp_mem
          rw [decide_eq_true_eq] at hpc
          exact ⟨p.2, Finset.mem_inter.mpr
            ⟨hmem p hp_pairs, hpc ▸ Finset.mem_smul_finset.mpr ⟨1, h1K, mul_one _⟩⟩⟩
      · exact Finset.singleton_nonempty s
    obtain ⟨g, hg⟩ := Finset.list_prod_nonempty (fun B hB ↦
      hM_ne B ((List.take_sublist (n_c c) M_c).subset hB))
    exact ⟨g, Finset.mem_tupleProd_iff.mpr
      ⟨M_c.take (n_c c), List.take_sublist _ _, List.length_take_of_le hlen_c, hg⟩⟩
  have hP_ne : P_prod.Nonempty :=
    (Finset.singleton_nonempty x).mul (Finset.list_prod_nonempty fun B hB ↦ by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hB
      exact hZ_ne c hc)
  have hP_sub_X : P_prod ⊆ X := by
    have hprod_sub : (U_list.map Z_c).prod ⊆
        Finset.tupleProd (U_list.flatMap fun c ↦
          (C_c c).map (· ∩ c) ++ (S_c c).map fun s ↦ ({s} : Finset G)) (m + 1) := by
      have h := Finset.list_prod_tupleProd_subset
        (U_list.map fun c ↦ ((C_c c).map (· ∩ c) ++ (S_c c).map fun s ↦ ({s} : Finset G), n_c c))
      simpa only [List.map_map, Function.comp_def, hn_sum, List.flatMap_map] using h
    have hmono : Finset.tupleProd (U_list.flatMap fun c ↦
          (C_c c).map (· ∩ c) ++ (S_c c).map fun s ↦ ({s} : Finset G)) (m + 1) ⊆
        Finset.tupleProd (U_list.flatMap fun c ↦
          C_c c ++ (S_c c).map fun s ↦ ({s} : Finset G)) (m + 1) := by
      refine Finset.tupleProd_mono_forall₂ ?_ (m + 1)
      have hfa : ∀ c : Finset G, List.Forall₂ (· ⊆ ·)
          ((C_c c).map (· ∩ c) ++ (S_c c).map fun s ↦ ({s} : Finset G))
          (C_c c ++ (S_c c).map fun s ↦ ({s} : Finset G)) := by
        intro c
        refine list_forall₂_append ?_ (List.forall₂_same.mpr fun _ _ ↦ Subset.rfl)
        rw [List.forall₂_map_left_iff]
        exact List.forall₂_same.mpr fun _ _ ↦ Finset.inter_subset_left
      clear hprod_sub
      induction U_list with
      | nil => exact .nil
      | cons c cs ih => exact list_forall₂_append (hfa c) ih
    have hflat_perm : (U_list.flatMap fun c ↦ C_c c ++ (S_c c).map fun s ↦ ({s} : Finset G)).Perm
        ((U_list.flatMap C_c) ++ (U_list.flatMap fun c ↦ (S_c c).map fun s ↦ ({s} : Finset G))) :=
      flatMap_pair_append_perm (U_list.map fun c ↦ (C_c c, (S_c c).map fun s ↦ ({s} : Finset G)))
        |> fun h ↦ by simpa [List.flatMap_map] using h
    have hC_sub_perm : (U_list.flatMap C_c).Perm (A_p :: pairs.map Prod.fst) := by
      have h1 : (U_list.flatMap C_c).Perm
          (U_list.flatMap fun c ↦ (if c = ca then [A_p] else []) ++ (pairs_c c).map Prod.fst) := by
        clear hprod_sub hmono hflat_perm
        induction U_list with
        | nil => simp
        | cons c cs ih => exact (hCc_perm c).append ih
      have h2 := flatMap_pair_append_perm
        (U_list.map fun c ↦ (if c = ca then [A_p] else [], (pairs_c c).map Prod.fst))
      simp only [List.flatMap_map] at h2
      have hhead : (U_list.flatMap fun c ↦ if c = ca then [A_p] else []).Perm [A_p] :=
        list_flatMap_ite_singleton hU_nd (Finset.mem_toList.mpr hca_U) A_p
      have htail : (U_list.flatMap fun c ↦ (pairs_c c).map Prod.fst).Perm (pairs.map Prod.fst) := by
        have h3 := (flatMap_filter_perm pairs (fun p ↦ p.2 • K) hU_nd).map Prod.fst
        have hfilt : (pairs.filter fun p ↦ decide (p.2 • K ∈ U_list)) = pairs := by
          rw [List.filter_eq_self]
          intro p hp
          refine decide_eq_true (Finset.mem_toList.mpr ?_)
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _
            (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)))
        rw [hfilt, List.map_flatMap] at h3
        exact h3
      exact h1.trans (h2.trans (hhead.append htail))
    have hS_perm :=
      (flatMap_filter_perm S_rem' (fun s ↦ s • K) hU_nd).map (fun s ↦ ({s} : Finset G))
    rw [List.map_flatMap] at hS_perm
    have hfull_perm :
        (U_list.flatMap fun c ↦ C_c c ++ (S_c c).map fun s ↦ ({s} : Finset G)).Perm
          ((A_p :: pairs.map Prod.fst) ++
            ((S_rem'.filter fun s ↦ decide (s • K ∈ U_list)).map fun s ↦ ({s} : Finset G))) :=
      hflat_perm.trans (hC_sub_perm.append hS_perm)
    have hfull_sub : ((A_p :: pairs.map Prod.fst) ++
          ((S_rem'.filter fun s ↦ decide (s • K ∈ U_list)).map fun s ↦ ({s} : Finset G))).Sublist
        (A_p :: R) :=
      (hw_sub.cons_cons A_p).append (List.filter_sublist.map _)
    intro w hw
    obtain ⟨x', hx', y, hy, rfl⟩ := Finset.mem_mul.mp hw
    obtain rfl := (Finset.mem_singleton.mp hx').symm
    have hy' : y ∈ Finset.tupleProd (A_p :: R) (m + 1) :=
      Finset.tupleProd_sublist hfull_sub (m + 1)
        (Finset.tupleProd_perm hfull_perm (m + 1) ▸ hmono (hprod_sub hy))
    dsimp only [X]
    rw [Finset.tupleProd_perm hL_perm (m + 2)]
    have hAR : Finset.tupleProd ({x} :: A_p :: R) (m + 2) =
        Finset.tupleProd (A_p :: ({x} : Finset G) :: R) (m + 2) :=
      Finset.tupleProd_perm (List.Perm.swap A_p {x} R) (m + 2)
    rw [← hAR, Finset.tupleProd_cons_succ]
    exact Finset.mem_union_left _ (Finset.mul_mem_mul (Finset.mem_singleton_self x) hy')
  have hU_coset : ∀ c ∈ U_list, ∃ g : G, c = g • K := by
    intro c hc
    have hcU := Finset.mem_toList.mp hc
    rcases Finset.mem_insert.mp hcU with rfl | hrest
    · exact ⟨a_p, rfl⟩
    · rcases Finset.mem_union.mp hrest with hp | hs
      · obtain ⟨p, _, hp_eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
        exact ⟨p.2, hp_eq.symm⟩
      · obtain ⟨s, _, hs_eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
        exact ⟨s, hs_eq.symm⟩
  let rep (c : Finset G) : G := if h : c ∈ U_list then (hU_coset c h).choose else 1
  have hrep : ∀ c ∈ U_list, c = rep c • K := by
    intro c hc
    dsimp only [rep]
    split_ifs
    · exact (hU_coset c hc).choose_spec
  have hP_sub_zK : P_prod ⊆ z • K := by
    let π_K := QuotientGroup.mk' H_K
    have hZc_sub : ∀ c ∈ U_list, Z_c c ⊆ (rep c ^ n_c c) • K := by
      intro c hc
      refine Finset.tupleProd_subset_pow_smul h1K hmulK fun B hB ↦ ?_
      rw [← hrep c hc]
      simp only [List.mem_append, List.mem_map] at hB
      rcases hB with ⟨A, _, rfl⟩ | ⟨s, hs, rfl⟩
      · exact Finset.inter_subset_right
      · obtain ⟨_, hsc⟩ := List.mem_filter.mp hs
        rw [decide_eq_true_eq] at hsc
        rw [Finset.singleton_subset_iff, ← hsc]
        exact Finset.mem_smul_finset.mpr ⟨1, h1K, mul_one s⟩
    have hprod_sub : (U_list.map Z_c).prod ⊆ (U_list.map fun c ↦ rep c ^ n_c c).prod • K := by
      refine Finset.list_prod_subset_smul h1K hmulK ?_
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr hZc_sub
    have hpi_eq : ∀ g₁ g₂ : G, g₁ • K = g₂ • K ↔ π_K g₁ = π_K g₂ := by
      intro g₁ g₂
      rw [Finset.smul_finset_eq_iff_of_subgroup h1K hmulK hinvK, hK, ← QuotientGroup.eq]
      exact eq_comm
    have hpi_rep : π_K (U_list.map fun c ↦ rep c ^ n_c c).prod =
        π_K (a_p * (pairs.map Prod.snd).prod * S_used.prod) := by
      have hterm : ∀ c ∈ U_list,
          π_K (rep c ^ n_c c) =
            (if c = ca then π_K a_p else 1) *
              ((pairs_c c).map fun p ↦ π_K p.2).prod *
              ((S_used.filter fun s ↦ decide (s • K = c)).map π_K).prod := by
        intro c hc
        have h1_c : (if c = ca then π_K a_p else 1) =
            (π_K (rep c)) ^ (if c = ca then 1 else 0) := by
          split_ifs with hca
          · rw [pow_one, (hpi_eq a_p (rep c)).mp (hca.symm.trans (hrep c hc))]
          · rw [pow_zero]
        have h2_c : ((pairs_c c).map fun p ↦ π_K p.2).prod =
            (π_K (rep c)) ^ (pairs_c c).length := by
          have hcongr : (pairs_c c).map (fun p ↦ π_K p.2) =
              List.replicate (pairs_c c).length (π_K (rep c)) := by
            refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
            have hi' : i < (pairs_c c).length := by simpa using hi
            simp only [List.getElem_map, List.getElem_replicate]
            have hmem_p := List.getElem_mem hi'
            have hpc := decide_eq_true_eq.mp (List.mem_filter.mp hmem_p).2
            exact (hpi_eq _ _).mp (hpc.trans (hrep c hc))
          rw [hcongr, List.prod_replicate]
        have h3_c : ((S_used.filter fun s ↦ decide (s • K = c)).map π_K).prod =
            (π_K (rep c)) ^ (S_used.filter fun s ↦ decide (s • K = c)).length := by
          have hcongr : (S_used.filter fun s ↦ decide (s • K = c)).map π_K =
              List.replicate (S_used.filter fun s ↦ decide (s • K = c)).length (π_K (rep c)) := by
            refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
            have hi' : i < (S_used.filter fun s ↦ decide (s • K = c)).length := by simpa using hi
            simp only [List.getElem_map, List.getElem_replicate]
            have hmem_s := List.getElem_mem hi'
            have hsc := decide_eq_true_eq.mp (List.mem_filter.mp hmem_s).2
            exact (hpi_eq _ _).mp (hsc.trans (hrep c hc))
          rw [hcongr, List.prod_replicate]
        dsimp only [n_c]
        rw [map_pow, h1_c, h2_c, h3_c, pow_add, pow_add]
      have hprod_congr : (U_list.map fun c ↦ π_K (rep c ^ n_c c)).prod =
          (U_list.map fun c ↦ (if c = ca then π_K a_p else 1) *
            ((pairs_c c).map fun p ↦ π_K p.2).prod *
            ((S_used.filter fun s ↦ decide (s • K = c)).map π_K).prod).prod := by
        congr 1
        exact List.map_congr_left hterm
      have hsplit_prod : ∀ xs : List (Finset G),
          (xs.map fun c ↦ (if c = ca then π_K a_p else 1) *
            ((pairs_c c).map fun p ↦ π_K p.2).prod *
            ((S_used.filter fun s ↦ decide (s • K = c)).map π_K).prod).prod =
          (xs.map fun c ↦ if c = ca then π_K a_p else 1).prod *
            (xs.map fun c ↦ ((pairs_c c).map fun p ↦ π_K p.2).prod).prod *
            (xs.map fun c ↦ ((S_used.filter fun s ↦ decide (s • K = c)).map π_K).prod).prod := by
        intro xs
        induction xs with
        | nil => simp
        | cons c cs ih =>
          simp only [List.map_cons, List.prod_cons, ih]
          ac_rfl
      have ha_prod : (U_list.map fun c ↦ if c = ca then π_K a_p else 1).prod = π_K a_p :=
        list_prod_ite_eq hU_nd (Finset.mem_toList.mpr hca_U) (π_K a_p)
      have hp_prod : (U_list.map fun c ↦ ((pairs_c c).map fun p ↦ π_K p.2).prod).prod =
          (pairs.map fun p ↦ π_K p.2).prod := by
        have hperm := (flatMap_filter_perm pairs (fun p ↦ p.2 • K) hU_nd).map (fun p ↦ π_K p.2)
        have hfilt : (pairs.filter fun p ↦ decide (p.2 • K ∈ U_list)) = pairs := by
          rw [List.filter_eq_self]
          intro p hp
          refine decide_eq_true (Finset.mem_toList.mpr ?_)
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _
            (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)))
        rw [hfilt, List.map_flatMap] at hperm
        rw [← hperm.prod_eq, list_prod_flatMap]
      have hs_prod : (U_list.map fun c ↦
            ((S_used.filter fun s ↦ decide (s • K = c)).map π_K).prod).prod =
          (S_used.map π_K).prod := by
        have hperm := (flatMap_filter_perm S_used (fun s ↦ s • K) hU_nd).map π_K
        have hfilt : (S_used.filter fun s ↦ decide (s • K ∈ U_list)) = S_used := by
          rw [List.filter_eq_self]
          intro s hs
          refine decide_eq_true (Finset.mem_toList.mpr ?_)
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _
            (List.mem_toFinset.mpr (List.mem_map.mpr ⟨s, hs, rfl⟩)))
        rw [hfilt, List.map_flatMap] at hperm
        rw [← hperm.prod_eq, list_prod_flatMap]
      have hmap_pi : π_K (U_list.map fun c ↦ rep c ^ n_c c).prod =
          (U_list.map fun c ↦ π_K (rep c ^ n_c c)).prod := by
        rw [map_list_prod, List.map_map]
        rfl
      have hmap_snd : (pairs.map fun p ↦ π_K p.2).prod = π_K (pairs.map Prod.snd).prod := by
        rw [map_list_prod, List.map_map]
        rfl
      rw [hmap_pi, hprod_congr, hsplit_prod, ha_prod, hp_prod, hs_prod, hmap_snd,
        ← map_list_prod π_K S_used, map_mul, map_mul]
    have hcoset_eq : (x * (U_list.map fun c ↦ rep c ^ n_c c).prod) • K = z • K := by
      rw [hpi_eq, map_mul, hpi_rep, hz_eq, map_mul, map_mul, map_mul, map_mul, map_mul]
      ac_rfl
    intro w hw
    obtain ⟨x', hx', y, hy, rfl⟩ := Finset.mem_mul.mp hw
    obtain rfl := (Finset.mem_singleton.mp hx').symm
    obtain ⟨k, hk, hky⟩ := Finset.mem_smul_finset.mp (hprod_sub hy)
    rw [← hcoset_eq]
    refine Finset.mem_smul_finset.mpr ⟨k, hk, ?_⟩
    simp only [smul_eq_mul] at hky ⊢
    rw [← hky]
    ac_rfl
  have hP_disj : Disjoint X' P_prod := by
    refine Finset.disjoint_left.mpr fun w hwX' hwP ↦ ?_
    obtain ⟨k, hk, hkw⟩ := Finset.mem_smul_finset.mp (hP_sub_zK hwP)
    simp only [smul_eq_mul] at hkw
    have hz_in : z ∈ X' * K := Finset.mem_mul.mpr
      ⟨w, hwX', k⁻¹, hinvK k hk, by rw [← hkw, mul_assoc, mul_inv_cancel, mul_one]⟩
    rw [hX'K] at hz_in
    exact hz_not hz_in
  set H' := MulAction.stabilizer G P_prod
  set K' := P_prod.mulStabilizer
  have hK' : ∀ g : G, g ∈ K' ↔ g ∈ H' :=
    fun g ↦ Finset.mem_mulStabilizer_iff_mem_stabilizer hP_ne
  have hK'_sub : K' ⊆ K := mulStabilizer_subset_of_subset_smul hP_ne hP_sub_zK hinvK hmulK
  let π' := QuotientGroup.mk' H'
  set P_Q := P_prod.image π'
  set K_Q := K.image π'
  set L'_Q := L'.map (Finset.image π')
  obtain ⟨hPQ_stab, _, hP_card⟩ := mulStabilizer_image_quotient_eq_one hP_ne
  have hPQ_eq : P_Q = ({π' x} : Finset (G ⧸ H')) * (U_list.map fun c ↦ (Z_c c).image π').prod := by
    simp only [P_Q, P_prod, Finset.image_mul, Finset.image_singleton,
      image_list_prod π' (U_list.map Z_c), List.map_map, Function.comp_def]
  have hZ_ne_Q : ∀ c ∈ U_list, ((Z_c c).image π').Nonempty :=
    fun c hc ↦ (hZ_ne c hc).image π'
  have hprod_ne_Q : (U_list.map fun c ↦ (Z_c c).image π').prod.Nonempty :=
    Finset.list_prod_nonempty fun B hB ↦ by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hB
      exact hZ_ne_Q c hc
  have hprod_stab_Q : (U_list.map fun c ↦ (Z_c c).image π').prod.mulStabilizer = {1} := by
    rw [← mulStabilizer_singleton_mul (π' x) hprod_ne_Q, ← hPQ_eq, hPQ_stab]
  have hZc_triv_Q : ∀ c ∈ U_list, #((Z_c c).image π').mulStabilizer = 1 := by
    intro c hc
    exact mulStabilizer_list_prod_eq_one
      (fun B hB ↦ by obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hB; exact hZ_ne_Q d hd)
      hprod_stab_Q _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  have hPQ_card_prod : #P_Q = #(U_list.map fun c ↦ (Z_c c).image π').prod := by
    rw [hPQ_eq, Finset.singleton_mul, Finset.card_smul_finset]
  have hsum_Z_le : (U_list.map fun c ↦ #((Z_c c).image π')).sum ≤ #P_Q + (U_list.length - 1) := by
    have hkneser := Finset.list_prod_card_mul_stabilizer_le
      (L := U_list.map fun c ↦ (Z_c c).image π') rfl (by simp [hU_ne])
      (fun B hB ↦ by obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hB; exact hZ_ne_Q c hc)
    rw [hprod_stab_Q, Finset.card_singleton, mul_one, List.length_map, ← hPQ_card_prod] at hkneser
    have hfun : (U_list.map fun c ↦ (Z_c c).image π').map (fun A ↦ #(A * {1})) =
        U_list.map fun c ↦ #((Z_c c).image π') := by
      simp [Finset.singleton_one]
    rwa [hfun] at hkneser
  obtain ⟨himg_K, hinter_K, hinj_K, hnu_K⟩ :=
    Finset.smul_image_quotient_props H' h1K hmulK hinvK hK' hK'_sub
  have hKQ_pos : 1 ≤ #K_Q := Finset.card_pos.mpr ⟨π' 1, Finset.mem_image_of_mem π' h1K⟩
  let Z_card (c : Finset G) : ℕ :=
    #((Z_c c).image π') + (if c = ca ∧ cx = ca then 1 else 0)
  have hcoset_bound : ∀ c ∈ U_list,
      n_c c * (#K_Q - 1) ≤
        Finset.cosetDelta L'_Q (m + 2) #K_Q (c.image π') + (Z_card c - 1) := by
    intro c hc
    obtain ⟨g_c, hg_c⟩ := hU_coset c hc
    have hc_Q_card : #(c.image π') = #K_Q := by
      rw [hg_c, himg_K g_c, Finset.card_smul_finset]
    have hn_pos_c : 1 ≤ n_c c := hn_pos c hc
    have hn_le_m1 : n_c c ≤ m + 1 := by
      have := List.single_le_sum (l := U_list.map n_c) (fun _ _ ↦ Nat.zero_le _)
        (n_c c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
      omega
    let M_Q : List (Finset (G ⧸ H')) :=
      (C'_c c).map (Finset.image π') ++ (S_c c).map fun s ↦ ({π' s} : Finset (G ⧸ H'))
    have hM_sub : M_Q.Sublist L'_Q := by
      simp only [L'_Q, L', List.map_append, List.map_map]
      refine ((hCc'_sub c).map _).append ?_
      have hs : (S_c c).map (fun s ↦ ({s} : Finset G)) |>.Sublist
          (S_rem'.map fun s ↦ ({s} : Finset G)) := List.filter_sublist.map _
      simpa [List.map_map, Function.comp_def] using hs.map (Finset.image π')
    have hM_inter : ∀ B ∈ M_Q, (B ∩ c.image π').Nonempty := by
      intro B hB
      simp only [M_Q, List.mem_append, List.mem_map] at hB
      rcases hB with ⟨A, hA, rfl⟩ | ⟨s, hs, rfl⟩
      · dsimp only [C'_c] at hA
        split_ifs at hA with hca
        · obtain ⟨hW_eq, _, _⟩ := hW_spec c
          rcases List.mem_append.mp hA with hA1 | hA2
          · have hA_pairs : A ∈ (pairs_c c).map Prod.fst := hW_eq ▸ List.mem_append_left _ hA1
            obtain ⟨p, hp_f, rfl⟩ := List.mem_map.mp hA_pairs
            obtain ⟨hp_p, hpc⟩ := List.mem_filter.mp hp_f
            refine ⟨π' p.2, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem π' (hmem p hp_p), ?_⟩⟩
            exact Finset.mem_image_of_mem π'
              ((decide_eq_true_eq.mp hpc) ▸ Finset.mem_smul_finset.mpr ⟨1, h1K, mul_one p.2⟩)
          · rcases List.mem_cons.mp hA2 with rfl | hA3
            · refine ⟨π' a_p, Finset.mem_inter.mpr
                ⟨Finset.mem_image_of_mem π' (Finset.mem_insert_of_mem ha_p), ?_⟩⟩
              exact Finset.mem_image_of_mem π'
                (hca ▸ Finset.mem_smul_finset.mpr ⟨1, h1K, mul_one a_p⟩)
            · have hA_pairs : A ∈ (pairs_c c).map Prod.fst := hW_eq ▸ List.mem_append_right _ hA3
              obtain ⟨p, hp_f, rfl⟩ := List.mem_map.mp hA_pairs
              obtain ⟨hp_p, hpc⟩ := List.mem_filter.mp hp_f
              refine ⟨π' p.2, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem π' (hmem p hp_p), ?_⟩⟩
              exact Finset.mem_image_of_mem π'
                ((decide_eq_true_eq.mp hpc) ▸ Finset.mem_smul_finset.mpr ⟨1, h1K, mul_one p.2⟩)
        · obtain ⟨p, hp_f, rfl⟩ := List.mem_map.mp hA
          obtain ⟨hp_p, hpc⟩ := List.mem_filter.mp hp_f
          refine ⟨π' p.2, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem π' (hmem p hp_p), ?_⟩⟩
          exact Finset.mem_image_of_mem π'
            ((decide_eq_true_eq.mp hpc) ▸ Finset.mem_smul_finset.mpr ⟨1, h1K, mul_one p.2⟩)
      · obtain ⟨_, hsc⟩ := List.mem_filter.mp hs
        rw [decide_eq_true_eq] at hsc
        refine ⟨π' s, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, ?_⟩⟩
        exact Finset.mem_image_of_mem π' (hsc ▸ Finset.mem_smul_finset.mpr ⟨1, h1K, mul_one s⟩)
    have hC'_len_c : (C'_c c).length = (if c = ca then 1 else 0) + (pairs_c c).length := by
      obtain ⟨hW_eq, _, _⟩ := hW_spec c
      have hlen_w : (W_pre c).length + (W_post c).length = (pairs_c c).length := by
        have := congrArg List.length hW_eq
        simpa using this.symm
      dsimp only [C'_c]
      split_ifs
      · simp; omega
      · simp
    have hS_used_le : (S_used.filter fun s ↦ decide (s • K = c)).length ≤ (S_c c).length :=
      (hSu_sub.filter _).length_le
    have hn_le_MQ : n_c c ≤ M_Q.length := by
      simp only [M_Q, List.length_append, List.length_map, hC'_len_c, n_c]
      omega
    have hextra : Finset.cosetNu L'_Q (c.image π') - M_Q.length ≤ (m + 2) - n_c c := by
      rw [hg_c, hnu_K L' g_c, ← hg_c]
      have hsing : ∀ s : G, (({s} : Finset G) ∩ c).Nonempty ↔ s ∈ c := fun s ↦
        ⟨fun ⟨y, hy⟩ ↦ by
          obtain ⟨hys, hyc⟩ := Finset.mem_inter.mp hy
          exact (Finset.mem_singleton.mp hys) ▸ hyc,
        fun hs ↦ ⟨s, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self s, hs⟩⟩⟩
      have hnu_split : Finset.cosetNu L' c = Finset.cosetNu C' c + (S_c c).length := by
        simp only [Finset.cosetNu_def, L', List.countP_append, List.countP_map]
        congr 1
        rw [List.countP_eq_length_filter]
        congr 1
        refine List.filter_congr fun s _ ↦ ?_
        simp only [Function.comp_def, decide_eq_decide]
        rw [hsing, hg_c, Finset.smul_finset_eq_iff_of_subgroup h1K hmulK hinvK]
        constructor
        · intro hs
          obtain ⟨y, hy, hy_eq⟩ := Finset.mem_smul_finset.mp hs
          simp only [smul_eq_mul] at hy_eq
          rwa [← hy_eq, inv_mul_cancel_left]
        · intro hs
          exact Finset.mem_smul_finset.mpr ⟨g_c⁻¹ * s, hs, by simp [mul_inv_cancel_left]⟩
      have hC'_nu_add : Finset.cosetNu C' c + (S_used.filter fun s ↦ decide (s • K = c)).length ≤
          m + 2 := by
        by_cases hSu0 : (S_used.filter fun s ↦ decide (s • K = c)).length = 0
        · rw [hSu0, add_zero]
          have hle1 : Finset.cosetNu C' c ≤ C'.length := List.countP_le_length
          have hC'_len : C'.length = C.length := by simp [C', C]
          omega
        · have hSu_pos : 1 ≤ (S_used.filter fun s ↦ decide (s • K = c)).length := by omega
          have hmax_c := hmax_e c hSu_pos
          have hpairs_le : (List.filter (fun A ↦ decide (A ∩ c).Nonempty)
              (pairs.map Prod.fst)).length ≤ pairs.length :=
            (List.length_filter_le _ _).trans_eq (List.length_map Prod.fst)
          have hS_le : (S_used.filter fun s ↦ decide (s • K = c)).length ≤ S_used.length :=
            List.length_filter_le _ _
          have hC'_perm : C'.Perm (insert x A_p :: C_other) := List.perm_middle
          have hC'_nu : Finset.cosetNu C' c ≤
              1 + (C_other.filter fun A ↦ decide (A ∩ c).Nonempty).length := by
            rw [Finset.cosetNu_perm hC'_perm, Finset.cosetNu_def, List.countP_cons,
              List.countP_eq_length_filter]
            by_cases hax : (insert x A_p ∩ c).Nonempty <;> simp [hax]
          omega
      have hMQ_len : M_Q.length = (C'_c c).length + (S_c c).length := by
        simp [M_Q]
      have hn_def : n_c c =
          (if c = ca then 1 else 0) + (pairs_c c).length +
            (S_used.filter fun s ↦ decide (s • K = c)).length := rfl
      split_ifs at hC'_len_c hn_def <;> omega
    let L₀ : List (Finset (G ⧸ H')) :=
      ((C_c c).map (· ∩ c)).map (Finset.image π') ++
        (S_c c).map fun s ↦ ({π' s} : Finset (G ⧸ H'))
    have hL₀_prod : Finset.tupleProd L₀ (n_c c) = (Z_c c).image π' := by
      dsimp only [L₀, Z_c]
      rw [Finset.tupleProd_map_hom π', List.map_append, List.map_map, List.map_map]
      simp only [Function.comp_def, Finset.image_singleton]
    have hL₀_ne : ∀ B ∈ ((C_c c).map (· ∩ c)).map (Finset.image π'), B.Nonempty := by
      intro B hB
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB₀
      refine Finset.Nonempty.image ?_ π'
      rcases List.mem_append.mp ((hCc_perm c).subset hA) with hA1 | hA2
      · split_ifs at hA1 with hca
        · obtain rfl := List.mem_singleton.mp hA1
          exact ⟨a_p, Finset.mem_inter.mpr ⟨ha_p,
            hca ▸ Finset.mem_smul_finset.mpr ⟨1, h1K, mul_one a_p⟩⟩⟩
        · exact absurd hA1 List.not_mem_nil
      · obtain ⟨p, hp_f, rfl⟩ := List.mem_map.mp hA2
        obtain ⟨hp_p, hpc⟩ := List.mem_filter.mp hp_f
        exact ⟨p.2, Finset.mem_inter.mpr ⟨hmem p hp_p,
          (decide_eq_true_eq.mp hpc) ▸ Finset.mem_smul_finset.mpr ⟨1, h1K, mul_one p.2⟩⟩⟩
    have hL₀_chain : DescChain (((C_c c).map (· ∩ c)).map (Finset.image π')) :=
      descChain_map_image π' (descChain_map_inter (descChain_sublist (hCc_sub c) hC_chain) c)
    have hCc_len_c : (C_c c).length = (if c = ca then 1 else 0) + (pairs_c c).length := by
      obtain ⟨hW_eq, _, _⟩ := hW_spec c
      have hlen_w : (W_pre c).length + (W_post c).length = (pairs_c c).length := by
        have := congrArg List.length hW_eq
        simpa using this.symm
      dsimp only [C_c]
      split_ifs
      · simp; omega
      · simp
    have hL₀_len1 : (((C_c c).map (· ∩ c)).map (Finset.image π')).length ≤ n_c c := by
      simp only [List.length_map, hCc_len_c, n_c]
      omega
    have hL₀_len2 : n_c c ≤ L₀.length := by
      simp only [L₀, List.length_append, List.length_map, hCc_len_c, n_c]
      omega
    have hih_Q := hIH_k (n_c c) (by omega) hn_pos_c
      (((C_c c).map (· ∩ c)).map (Finset.image π')) ((S_c c).map π')
      hL₀_ne hL₀_chain hL₀_len1 (by simpa [L₀, List.map_map, Function.comp_def] using hL₀_len2)
    have hL₀_eq_def : (((C_c c).map (· ∩ c)).map (Finset.image π') ++
        ((S_c c).map π').map fun q ↦ ({q} : Finset (G ⧸ H'))) = L₀ := by
      simp [L₀, List.map_map, Function.comp_def]
    dsimp only at hih_Q
    rw [hL₀_eq_def, hL₀_prod, hZc_triv_Q c hc, mul_one] at hih_Q
    have hpsi_L₀ : Finset.mulTuplePsi L₀ (n_c c) ((Z_c c).image π').mulStabilizer =
        ∑ q ∈ Finset.tupleSupp L₀, min (n_c c) (Finset.tupleMu L₀ q) :=
      Finset.mulTuplePsi_eq_sum_of_card_eq_one L₀ (n_c c)
        (Finset.one_mem_mulStabilizer (hZ_ne_Q c hc)) (hZc_triv_Q c hc)
    rw [hpsi_L₀] at hih_Q
    have hS_inter_Q : ((S_c c).map fun s ↦ ({π' s} : Finset (G ⧸ H'))).map (· ∩ c.image π') =
        (S_c c).map fun s ↦ ({π' s} : Finset (G ⧸ H')) := by
      rw [List.map_map]
      refine List.map_congr_left fun s hs ↦ ?_
      obtain ⟨_, hsc⟩ := List.mem_filter.mp hs
      rw [decide_eq_true_eq] at hsc
      simp only [Function.comp_def, Finset.inter_eq_left, Finset.singleton_subset_iff]
      exact Finset.mem_image_of_mem π' (hsc ▸ Finset.mem_smul_finset.mpr ⟨1, h1K, mul_one s⟩)
    have hpairs_inter_Q : ∀ A : Finset G, (A.image π') ∩ (c.image π') = (A ∩ c).image π' := by
      intro A
      rw [hg_c, hinter_K A g_c]
    have hih_MQ : ∑ q ∈ Finset.tupleSupp (M_Q.map (· ∩ c.image π')),
          min (n_c c) (Finset.tupleMu (M_Q.map (· ∩ c.image π')) q) ≤
        Z_card c + (n_c c - 1) := by
      by_cases hboth : c = ca ∧ cx = ca
      · have hmu_le : ∀ q : G ⧸ H',
            Finset.tupleMu (M_Q.map (· ∩ c.image π')) q ≤
              Finset.tupleMu L₀ q + if q = π' x then 1 else 0 := by
          intro q
          have hC_map : ((C'_c c).map (Finset.image π')).map (· ∩ c.image π') =
              (W_pre c).map (fun A ↦ (A ∩ c).image π') ++
                ((insert x A_p ∩ c).image π') ::
                  (W_post c).map (fun A ↦ (A ∩ c).image π') := by
            rw [List.map_map]
            simp only [Function.comp_def, hpairs_inter_Q]
            simp only [C'_c, hboth.1, ↓reduceIte, List.map_append, List.map_cons]
          have hC0_map : ((C_c c).map (· ∩ c)).map (Finset.image π') =
              (W_pre c).map (fun A ↦ (A ∩ c).image π') ++
                ((A_p ∩ c).image π') ::
                  (W_post c).map (fun A ↦ (A ∩ c).image π') := by
            simp only [C_c, hboth.1, ↓reduceIte, List.map_append, List.map_cons,
              List.map_map, Function.comp_def]
          simp only [M_Q, L₀, List.map_append, hS_inter_Q, Finset.tupleMu_def, List.countP_append,
            hC_map, hC0_map, List.countP_cons, decide_eq_true_eq]
          have hx_ins : (q ∈ (insert x A_p ∩ c).image π') →
              q ∈ (A_p ∩ c).image π' ∨ q = π' x := by
            intro hq
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hq
            obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
            rcases Finset.mem_insert.mp hy1 with rfl | hyA
            · exact Or.inr rfl
            · exact Or.inl (Finset.mem_image_of_mem π' (Finset.mem_inter.mpr ⟨hyA, hy2⟩))
          have hineq : (if q ∈ (insert x A_p ∩ c).image π' then 1 else 0) ≤
              (if q ∈ (A_p ∩ c).image π' then 1 else 0) + (if q = π' x then 1 else 0) := by
            by_cases h1 : q ∈ (insert x A_p ∩ c).image π'
            · rcases hx_ins h1 with h2 | h3
              · split_ifs <;> omega
              · split_ifs <;> omega
            · split_ifs <;> omega
          omega
        have hsum_all := sum_min_le_add_one
          (Finset.tupleSupp (M_Q.map (· ∩ c.image π')) ∪ Finset.tupleSupp L₀)
          (Finset.tupleMu (M_Q.map (· ∩ c.image π')))
          (Finset.tupleMu L₀) (n_c c) (π' x) hmu_le
        have hsub1 : ∑ q ∈ Finset.tupleSupp (M_Q.map (· ∩ c.image π')),
            min (n_c c) (Finset.tupleMu (M_Q.map (· ∩ c.image π')) q) ≤
            ∑ q ∈ Finset.tupleSupp (M_Q.map (· ∩ c.image π')) ∪ Finset.tupleSupp L₀,
              min (n_c c) (Finset.tupleMu (M_Q.map (· ∩ c.image π')) q) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ ↦ Nat.zero_le _
        have heq2 : ∑ q ∈ Finset.tupleSupp (M_Q.map (· ∩ c.image π')) ∪ Finset.tupleSupp L₀,
            min (n_c c) (Finset.tupleMu L₀ q) =
            ∑ q ∈ Finset.tupleSupp L₀, min (n_c c) (Finset.tupleMu L₀ q) := by
          symm
          refine Finset.sum_subset Finset.subset_union_right fun q _ hq ↦ ?_
          rw [Finset.tupleMu_eq_zero_of_notMem hq, Nat.min_zero]
        rw [heq2] at hsum_all
        have hZ_eq : Z_card c = #((Z_c c).image π') + 1 := by
          simp only [Z_card, hboth.1, hboth.2, and_self, ↓reduceIte]
        rw [hZ_eq]
        omega
      · have hlist_eq : M_Q.map (· ∩ c.image π') = L₀ := by
          simp only [M_Q, L₀, List.map_append, hS_inter_Q]
          congr 1
          simp only [List.map_map, Function.comp_def, hpairs_inter_Q]
          dsimp only [C'_c, C_c]
          split_ifs with hca
          · simp only [List.map_append, List.map_cons]
            congr 2
            have hx_not_c : x ∉ c := by
              intro hxc
              apply hboth ⟨hca, ?_⟩
              rw [hca] at hxc
              change x • K = a_p • K
              rw [Finset.smul_finset_eq_iff_of_subgroup h1K hmulK hinvK]
              dsimp only [ca] at hxc
              obtain ⟨k, hk, hkx⟩ := Finset.mem_smul_finset.mp hxc
              simp only [smul_eq_mul] at hkx
              rwa [← hkx, inv_mul_cancel_left]
            have hinter_eq : insert x A_p ∩ c = A_p ∩ c := by
              ext y
              simp only [Finset.mem_inter, Finset.mem_insert]
              exact ⟨fun ⟨hy, hyc⟩ ↦ ⟨hy.resolve_left fun h ↦ hx_not_c (h ▸ hyc), hyc⟩,
                fun ⟨hy, hyc⟩ ↦ ⟨Or.inr hy, hyc⟩⟩
            rw [hinter_eq]
          · rfl
        rw [hlist_eq]
        have hZ_eq : Z_card c = #((Z_c c).image π') := by
          simp only [Z_card, hboth, ↓reduceIte, add_zero]
        rw [hZ_eq]
        exact hih_Q
    have hZ1 : 1 ≤ Z_card c := by
      have hpos : 1 ≤ #((Z_c c).image π') := Finset.card_pos.mpr (hZ_ne_Q c hc)
      dsimp only [Z_card]
      omega
    exact Finset.mul_pred_le_cosetDelta_add hc_Q_card hKQ_pos hn_pos_c (by omega)
      hM_sub hM_inter hn_le_MQ hextra hZ1 hih_MQ
  have hsum_coset : (m + 1) * (#K_Q - 1) ≤
      (∑ c ∈ U, Finset.cosetDelta L'_Q (m + 2) #K_Q (c.image π')) + #P_Q := by
    have hU_eq : U_list.toFinset = U := by ext c; simp [U_list]
    have hsum1 : ∑ c ∈ U, n_c c * (#K_Q - 1) ≤
        ∑ c ∈ U, (Finset.cosetDelta L'_Q (m + 2) #K_Q (c.image π') + (Z_card c - 1)) :=
      Finset.sum_le_sum fun c hc ↦ hcoset_bound c (Finset.mem_toList.mpr hc)
    have hlhs : ∑ c ∈ U, n_c c * (#K_Q - 1) = (m + 1) * (#K_Q - 1) := by
      have hsm : ∀ (s : Finset (Finset G)) (f : Finset G → ℕ) (a : ℕ),
          ∑ c ∈ s, f c * a = (∑ c ∈ s, f c) * a := by
        intro s f a
        induction s using Finset.induction_on with
        | empty => simp
        | insert c s hc ih => rw [Finset.sum_insert hc, Finset.sum_insert hc, ih, add_mul]
      rw [hsm, ← hU_eq, List.sum_toFinset _ hU_nd, hn_sum]
    have hZ_sum_le : ∑ c ∈ U, (Z_card c - 1) ≤ #P_Q := by
      have hpos : ∀ c ∈ U, 1 ≤ #((Z_c c).image π') :=
        fun c hc ↦ Finset.card_pos.mpr (hZ_ne_Q c (Finset.mem_toList.mpr hc))
      have hpart1 : (∑ c ∈ U, (#((Z_c c).image π') - 1)) + #U =
          ∑ c ∈ U, #((Z_c c).image π') := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c hc ↦ Nat.sub_add_cancel (hpos c hc)
      have hpart2 : ∑ c ∈ U, (Z_card c - 1) =
          (∑ c ∈ U, (#((Z_c c).image π') - 1)) +
            ∑ c ∈ U, (if c = ca ∧ cx = ca then 1 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        have := hpos c hc
        simp only [Z_card]
        omega
      have hsum_Z_fin : ∑ c ∈ U, #((Z_c c).image π') ≤ #P_Q + (#U - 1) := by
        calc ∑ c ∈ U, #((Z_c c).image π')
            = (U_list.map fun c ↦ #((Z_c c).image π')).sum := by
              rw [← hU_eq, List.sum_toFinset _ hU_nd]
          _ ≤ #P_Q + (U_list.length - 1) := hsum_Z_le
          _ = #P_Q + (#U - 1) := by simp only [U_list, Finset.length_toList]
      have hca_le1 : ∑ c ∈ U, (if c = ca ∧ cx = ca then 1 else 0) ≤ 1 := by
        calc ∑ c ∈ U, (if c = ca ∧ cx = ca then 1 else 0)
            ≤ ∑ c ∈ U, (if c = ca then 1 else 0) :=
              Finset.sum_le_sum fun c _ ↦ by
                split_ifs with h1 h2
                · exact le_rfl
                · exact absurd h1.1 h2
                · exact Nat.zero_le 1
                · exact le_rfl
          _ = 1 := by
              rw [← hU_eq, List.sum_toFinset _ hU_nd]
              exact list_sum_ite_eq_one hU_nd (Finset.mem_toList.mpr hca_U)
      have hU_pos : 1 ≤ #U := Finset.card_pos.mpr ⟨ca, hca_U⟩
      have hPQ_pos : 1 ≤ #P_Q := Finset.card_pos.mpr (hP_ne.image π')
      omega
    have hsum_split :
        ∑ c ∈ U, (Finset.cosetDelta L'_Q (m + 2) #K_Q (c.image π') + (Z_card c - 1)) =
          (∑ c ∈ U, Finset.cosetDelta L'_Q (m + 2) #K_Q (c.image π')) +
            ∑ c ∈ U, (Z_card c - 1) := Finset.sum_add_distrib
    rw [hlhs, hsum_split] at hsum1
    omega
  have hdelta_sum :
      (∑ c ∈ U, Finset.cosetDelta L'_Q (m + 2) #K_Q (c.image π')) +
        Finset.mulTuplePsi L'_Q (m + 2) {1} ≤
      Finset.mulTuplePsi L'_Q (m + 2) K_Q := by
    have hE_coset : ∀ d ∈ U.image (Finset.image π'), ∃ q : G ⧸ H', d = q • K_Q := by
      intro d hd
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨g, rfl⟩ := hU_coset c (Finset.mem_toList.mpr hc)
      exact ⟨π' g, himg_K g⟩
    have h1KQ : (1 : G ⧸ H') ∈ K_Q := Finset.mem_image_of_mem π' h1K
    have hmulKQ : ∀ a ∈ K_Q, ∀ b ∈ K_Q, a * b ∈ K_Q := by
      intro aQ haQ bQ hbQ
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp haQ
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hbQ
      exact Finset.mem_image.mpr ⟨a * b, hmulK a ha b hb, map_mul π' a b⟩
    have hinvKQ : ∀ a ∈ K_Q, a⁻¹ ∈ K_Q := by
      intro aQ haQ
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp haQ
      exact Finset.mem_image.mpr ⟨a⁻¹, hinvK a ha, map_inv π' a⟩
    have hsum_img : ∑ d ∈ U.image (Finset.image π'), Finset.cosetDelta L'_Q (m + 2) #K_Q d =
        ∑ c ∈ U, Finset.cosetDelta L'_Q (m + 2) #K_Q (c.image π') := by
      refine Finset.sum_image fun c₁ hc₁ c₂ hc₂ hceq ↦ ?_
      obtain ⟨g₁, rfl⟩ := hU_coset c₁ (Finset.mem_toList.mpr hc₁)
      obtain ⟨g₂, rfl⟩ := hU_coset c₂ (Finset.mem_toList.mpr hc₂)
      exact (hinj_K g₁ g₂).mp hceq
    rw [← hsum_img]
    exact Finset.sum_cosetDelta_le_sub_mulTuplePsi h1KQ hmulKQ hinvKQ L'_Q (m + 2) hE_coset
  obtain ⟨hK_card, hpsi_K⟩ :=
    Finset.mulTuplePsi_subgroup_quotient H' h1K hmulK hinvK hK' hK'_sub L' (m + 2)
  have hpsi_K' : Finset.mulTuplePsi L' (m + 2) K' =
      Finset.mulTuplePsi L'_Q (m + 2) {1} * #K' := by
    rw [Finset.mulTuplePsi_eq_quotient H' hK' L' (m + 2), Finset.mulTuplePsi_singleton_one]
  have hmain_Q : Finset.mulTuplePsi L'_Q (m + 2) {1} + (m + 1) * (#K_Q - 1) ≤
      Finset.mulTuplePsi L'_Q (m + 2) K_Q + #P_Q := by omega
  have hmain_mul : Finset.mulTuplePsi L'_Q (m + 2) {1} * #K' + (m + 1) * (#K_Q - 1) * #K' ≤
      Finset.mulTuplePsi L'_Q (m + 2) K_Q * #K' + #P_Q * #K' := by
    have := Nat.mul_le_mul_right #K' hmain_Q
    simpa only [add_mul, mul_assoc] using this
  have hK_split : (m + 1) * #K = (m + 1) * (#K_Q - 1) * #K' + (m + 1) * #K' := by
    calc (m + 1) * #K = (m + 1) * ((#K_Q - 1 + 1) * #K') := by
          dsimp only [K_Q]
          rw [hK_card, Nat.sub_add_cancel hKQ_pos]
      _ = (m + 1) * (#K_Q - 1) * #K' + (m + 1) * #K' := by
          simp only [add_mul, mul_add, one_mul, mul_assoc]
  rw [← hpsi_K', ← hpsi_K] at hmain_mul
  dsimp only [P_Q, K_Q, L'_Q, K'] at hmain_mul hK_split hP_card
  rw [← hP_card] at hmain_mul
  refine ⟨P_prod, hP_ne, hP_disj, hP_sub_X, hK'_sub, ?_⟩
  rw [Finset.card_union_of_disjoint hP_disj]
  omega

end SubproductChainStep

end Finset
