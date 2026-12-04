module

public import PaperLib.Combinatorics.Additive.Kneser
public import PaperLib.Combinatorics.Additive.SubproductChainStep
public import PaperLib.Combinatorics.Additive.TupleSubproduct

/-!
# Chain-Singleton Absorption for Tuple Subproducts

This module proves the chain-singleton absorption inequality
`Finset.mulTuplePsi_chain_le_card_tupleProd_add` (and additively
`Finset.addTuplePsi_chain_le_card_tupleSum_add`) for a descending chain of nonempty finsets `C`
followed by singletons, which serves as the inductive engine for the DeVos–Goddyn–Mohar theorem
in `PaperLib.Combinatorics.Additive.SubproductStabilizer`.

## Main declarations

- `Finset.mulTuplePsi_chain_le_card_tupleProd_add`,
  `Finset.addTuplePsi_chain_le_card_tupleSum_add`: chain-singleton absorption bound for
  `Finset.mulTuplePsi` and `Finset.addTuplePsi`.
-/

@[expose] public section

open scoped Finset Pointwise

namespace Finset

section SubproductChain

universe u

@[to_additive]
private lemma mulTuplePsi_eq_of_insert_notMem {G : Type*} [CommGroup G] [DecidableEq G]
    (C_pre C_post : List (Finset G)) (A_p : Finset G) {x : G} (hx : x ∉ A_p)
    (S_rem' : List G) (k : ℕ) :
    Finset.mulTuplePsi ((C_pre ++ A_p :: C_post) ++ (x :: S_rem').map ({·})) k {1} =
      Finset.mulTuplePsi ((C_pre ++ insert x A_p :: C_post) ++ S_rem'.map ({·})) k {1} := by
  set L := (C_pre ++ A_p :: C_post) ++ (x :: S_rem').map ({·})
  set L' := (C_pre ++ insert x A_p :: C_post) ++ S_rem'.map ({·})
  set R := (C_pre ++ C_post) ++ S_rem'.map ({·})
  have hL : L.Perm (A_p :: ({x} : Finset G) :: R) := by
    simpa [L, R, List.map_cons] using
      list_sublist_perm_of_append_cons C_pre C_post A_p ({x} : Finset G) (S_rem'.map ({·}))
  have hL' : L'.Perm (insert x A_p :: R) := List.perm_middle.append_right _
  rw [Finset.mulTuplePsi_perm hL, Finset.mulTuplePsi_perm hL',
    Finset.mulTuplePsi_singleton_one, Finset.mulTuplePsi_singleton_one]
  have hsupp : Finset.tupleSupp (A_p :: ({x} : Finset G) :: R) =
      Finset.tupleSupp (insert x A_p :: R) := by
    ext g
    simp only [Finset.mem_tupleSupp_iff, List.mem_cons]
    constructor
    · rintro ⟨B, hBA | hBx | hB, hg⟩
      · exact ⟨insert x A_p, Or.inl rfl, Finset.mem_insert_of_mem (hBA ▸ hg)⟩
      · rw [hBx, Finset.mem_singleton] at hg
        exact ⟨insert x A_p, Or.inl rfl, hg ▸ Finset.mem_insert_self x A_p⟩
      · exact ⟨B, Or.inr hB, hg⟩
    · rintro ⟨B, hBins | hB, hg⟩
      · rw [hBins] at hg
        rcases Finset.mem_insert.mp hg with hgx | hgA
        · rw [hgx]
          exact ⟨{x}, Or.inr (Or.inl rfl), Finset.mem_singleton_self _⟩
        · exact ⟨A_p, Or.inl rfl, hgA⟩
      · exact ⟨B, Or.inr (Or.inr hB), hg⟩
  rw [hsupp]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  congr 1
  simp only [Finset.tupleMu_def, List.countP_cons, decide_eq_true_eq, Finset.mem_singleton]
  by_cases hgx : g = x
  · subst hgx
    simp only [Finset.mem_insert, true_or, hx, ↓reduceIte]
  · simp [Finset.mem_insert, hgx]

@[to_additive]
private lemma mulTuplePsi_chain_descent :
    ∀ {m : ℕ} (n : ℕ) {G : Type u} [CommGroup G] [DecidableEq G]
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
      m + 2 ≤ L.length → #X.mulStabilizer = 1 → x ∉ A_p →
      (∀ g, g ∈ K ↔ g ∈ H_K) → Finset.tupleProd L' (m + 2) ⊆ X' → X' ⊆ X → X' * K = X' →
      Finset.mulTuplePsi L' (m + 2) K ≤ #X' + (m + 1) * #K → #X - #X' = n →
      Finset.mulTuplePsi L (m + 2) {1} ≤ #X + (m + 1) := by
  intro m n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ C_pre C_post A_p x S_rem' X' K H_K hIH_k C C' L L' X
      hC_ne hC_chain hC_len hm_len htriv hx_not hK hX'₀ hX'sub hX'K h_inv hn
    have h1K : (1 : G) ∈ K := (hK 1).mpr H_K.one_mem
    have hK_pos : 1 ≤ #K := Finset.card_pos.mpr ⟨1, h1K⟩
    by_cases hK1 : #K = 1
    · have hpsi_eq : Finset.mulTuplePsi L' (m + 2) K = Finset.mulTuplePsi L' (m + 2) {1} := by
        rw [Finset.mulTuplePsi_eq_sum_of_card_eq_one L' (m + 2) h1K hK1,
          Finset.mulTuplePsi_singleton_one]
      rw [hK1, mul_one, hpsi_eq, ← mulTuplePsi_eq_of_insert_notMem C_pre C_post A_p hx_not S_rem']
        at h_inv
      have hcard_le := Finset.card_le_card hX'sub
      dsimp only [L, C]
      omega
    · have hK_gt : 1 < #K := by omega
      obtain ⟨P_prod, hP_ne, hP_disj, hP_sub_X, hK'_sub, hP_psi⟩ :=
        mulTuplePsi_chain_step_Pprod C_pre C_post A_p x S_rem' X' K H_K hIH_k
          hC_ne hC_chain hC_len hm_len htriv hK hK_gt hX'₀ hX'sub hX'K h_inv
      have hX''sub : X' ∪ P_prod ⊆ X := Finset.union_subset hX'sub hP_sub_X
      have hlt : #X - #(X' ∪ P_prod) < n := by
        have hP_pos : 0 < #P_prod := Finset.card_pos.mpr hP_ne
        have hcard_un : #(X' ∪ P_prod) = #X' + #P_prod := Finset.card_union_of_disjoint hP_disj
        have hle_X := Finset.card_le_card hX''sub
        omega
      have hX''K' : (X' ∪ P_prod) * P_prod.mulStabilizer = X' ∪ P_prod := by
        rw [Finset.union_mul, Finset.mul_mulStabilizer_eq_self hP_ne]
        congr 1
        refine Finset.Subset.antisymm ?_ ?_
        · exact (Finset.mul_subset_mul_left hK'_sub).trans hX'K.subset
        · intro w hw
          exact Finset.mem_mul.mpr ⟨w, hw, 1, Finset.one_mem_mulStabilizer hP_ne, mul_one w⟩
      exact ih (#X - #(X' ∪ P_prod)) hlt C_pre C_post A_p x S_rem' (X' ∪ P_prod)
        P_prod.mulStabilizer (MulAction.stabilizer G P_prod) hIH_k hC_ne hC_chain hC_len hm_len
        htriv hx_not (fun g ↦ Finset.mem_mulStabilizer_iff_mem_stabilizer hP_ne)
        (hX'₀.trans Finset.subset_union_left) hX''sub hX''K' hP_psi rfl

private lemma list_exists_first_not_mem {α : Type*} (x : α) :
    ∀ C : List (Finset α), (∃ A ∈ C, x ∉ A) →
      ∃ C_pre C_post : List (Finset α), ∃ A_p : Finset α,
        C = C_pre ++ A_p :: C_post ∧ x ∉ A_p ∧ ∀ A ∈ C_pre, x ∈ A
  | [], ⟨_, hmem, _⟩ => absurd hmem List.not_mem_nil
  | A :: C, ⟨B, hB, hxB⟩ => by
    by_cases hxA : x ∈ A
    · rcases List.mem_cons.mp hB with rfl | hBC
      · exact absurd hxA hxB
      · obtain ⟨pre, post, A_p, rfl, hxAp, hpre⟩ := list_exists_first_not_mem x C ⟨B, hBC, hxB⟩
        refine ⟨A :: pre, post, A_p, rfl, hxAp, fun D hD ↦ ?_⟩
        rcases List.mem_cons.mp hD with hD1 | hD'
        · exact hD1 ▸ hxA
        · exact hpre D hD'
    · exact ⟨[], C, A, rfl, hxA, fun _ h ↦ absurd h List.not_mem_nil⟩

/-- Chain-singleton absorption bound (multiplicative): for any descending chain `C` of nonempty
finsets followed by singletons `S_rem` (`1 ≤ k`, `C.length ≤ k ≤ C.length + S_rem.length`),
`mulTuplePsi L k X.mulStabilizer ≤ #X + (k - 1) * #X.mulStabilizer`, where `X := tupleProd L k`. -/
@[to_additive
/-- Chain-singleton absorption bound (additive): for any descending chain `C` of nonempty finsets
followed by singletons `S_rem` (`1 ≤ k`, `C.length ≤ k ≤ C.length + S_rem.length`),
`addTuplePsi L k X.addStabilizer ≤ #X + (k - 1) * #X.addStabilizer`, where `X := tupleSum L k`. -/]
theorem mulTuplePsi_chain_le_card_tupleProd_add :
    ∀ (k : ℕ), 1 ≤ k →
      ∀ {G : Type u} [CommGroup G] [DecidableEq G] (C : List (Finset G)) (S_rem : List G),
        (∀ A ∈ C, A.Nonempty) → DescChain C → C.length ≤ k →
        k ≤ (C ++ S_rem.map fun x ↦ ({x} : Finset G)).length →
        let L := C ++ S_rem.map fun x ↦ ({x} : Finset G)
        let X := Finset.tupleProd L k
        Finset.mulTuplePsi L k X.mulStabilizer ≤ #X + (k - 1) * #X.mulStabilizer := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k hIH_k =>
    intro hk1 G _ _ C S_rem hC_ne hC_chain hC_len hL_len
    suffices h_inner :
        ∀ (s_len : ℕ) {Q : Type u} [CommGroup Q] [DecidableEq Q]
          (C₀ : List (Finset Q)) (S₀ : List Q),
          S₀.length = s_len → (∀ A ∈ C₀, A.Nonempty) → DescChain C₀ → C₀.length ≤ k →
          k ≤ (C₀ ++ S₀.map fun q ↦ ({q} : Finset Q)).length →
          let L₀ := C₀ ++ S₀.map fun q ↦ ({q} : Finset Q)
          let X₀ := Finset.tupleProd L₀ k
          Finset.mulTuplePsi L₀ k X₀.mulStabilizer ≤ #X₀ + (k - 1) * #X₀.mulStabilizer from
      h_inner S_rem.length C S_rem rfl hC_ne hC_chain hC_len hL_len
    intro s_len
    induction s_len using Nat.strong_induction_on with
    | ind s_len ih_s =>
      intro Q _ _ C₀ S₀ hs_len hC₀_ne hC₀_chain hC₀_len hL₀_len L₀ X₀
      have hX₀_ne : X₀.Nonempty := by
        have hL₀_ne : ∀ B ∈ L₀, B.Nonempty := by
          intro B hB
          simp only [L₀, List.mem_append, List.mem_map] at hB
          rcases hB with hBC | ⟨s, _, rfl⟩
          · exact hC₀_ne B hBC
          · exact Finset.singleton_nonempty s
        obtain ⟨g, hg⟩ := Finset.list_prod_nonempty fun B hB ↦
          hL₀_ne B ((List.take_sublist k L₀).subset hB)
        exact ⟨g, Finset.mem_tupleProd_iff.mpr
          ⟨L₀.take k, List.take_sublist k L₀, List.length_take_of_le hL₀_len, hg⟩⟩
      set H := MulAction.stabilizer Q X₀
      let π := QuotientGroup.mk' H
      obtain ⟨_, _, hX₀_card⟩ := mulStabilizer_image_quotient_eq_one hX₀_ne
      have hpsi_Q : Finset.mulTuplePsi L₀ k X₀.mulStabilizer =
          Finset.mulTuplePsi (L₀.map (Finset.image π)) k {1} * #X₀.mulStabilizer := by
        rw [Finset.mulTuplePsi_eq_quotient H
            (fun g ↦ Finset.mem_mulStabilizer_iff_mem_stabilizer hX₀_ne),
          Finset.mulTuplePsi_singleton_one]
      have hXQ_eq : X₀.image π = Finset.tupleProd (L₀.map (Finset.image π)) k :=
        Finset.tupleProd_map_hom π L₀ k
      have hLQ_eq : L₀.map (Finset.image π) =
          C₀.map (Finset.image π) ++ (S₀.map π).map fun q ↦ ({q} : Finset (Q ⧸ H)) := by
        simp [L₀, List.map_append, List.map_map, Function.comp_def]
      rw [hpsi_Q, hX₀_card, ← add_mul]
      refine Nat.mul_le_mul_right _ ?_
      rw [hXQ_eq, hLQ_eq]
      set C_q := C₀.map (Finset.image π)
      set S_q := S₀.map π
      set L_q := C_q ++ S_q.map fun q ↦ ({q} : Finset (Q ⧸ H))
      change Finset.mulTuplePsi L_q k {1} ≤ #(Finset.tupleProd L_q k) + (k - 1)
      have hCq_ne : ∀ B ∈ C_q, B.Nonempty := by
        intro B hB
        obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
        exact (hC₀_ne A hA).image π
      have hCq_chain : DescChain C_q := descChain_map_image π hC₀_chain
      have hCq_len : C_q.length ≤ k := by simpa [C_q] using hC₀_len
      have hLq_len : k ≤ L_q.length := by simpa [L_q, C_q, S_q] using hL₀_len
      have htriv : #(Finset.tupleProd L_q k).mulStabilizer = 1 := by
        obtain ⟨_, htriv', _⟩ := mulStabilizer_image_quotient_eq_one hX₀_ne
        rwa [← hLQ_eq, ← hXQ_eq]
      have hSq_len : S_q.length = s_len := by simpa [S_q] using hs_len
      cases k with
      | zero => omega
      | succ k' =>
        cases k' with
        | zero => exact mulTuplePsi_chain_k_one C_q S_q
        | succ m =>
          by_cases hfull : L_q.length = m + 2
          · rw [Finset.mulTuplePsi_singleton_one]
            refine Finset.tupleProd_full_length_bound hk1 hfull ?_ htriv
            intro B hB
            simp only [L_q, List.mem_append, List.mem_map] at hB
            rcases hB with hBC | ⟨q, _, rfl⟩
            · exact hCq_ne B hBC
            · exact Finset.singleton_nonempty q
          · have hlt_len : m + 2 < L_q.length := lt_of_le_of_ne hLq_len (Ne.symm hfull)
            by_cases hC_all : C_q.length < m + 2 ∧ ∃ x ∈ S_q, ∀ A ∈ C_q, x ∈ A
            · obtain ⟨hC_lt, x, hxS, hxC⟩ := hC_all
              obtain ⟨S_pre, S_post, hSq_eq⟩ := List.append_of_mem hxS
              set S₁ := S_pre ++ S_post
              have hS₁_perm : S_q.Perm (x :: S₁) := hSq_eq ▸ List.perm_middle
              have hLq_perm : L_q.Perm ((C_q ++ [{x}]) ++ S₁.map ({·})) :=
                (List.Perm.append_left C_q (hS₁_perm.map _)).trans (by simp [List.map_cons])
              rw [Finset.mulTuplePsi_perm hLq_perm, Finset.tupleProd_perm hLq_perm]
              have ih_res := ih_s S₁.length (by
                have := hSq_eq ▸ hSq_len
                simp only [List.length_append, List.length_cons] at this
                simp only [S₁, List.length_append]; omega)
                (C_q ++ [{x}]) S₁ rfl
                (fun B hB ↦ by
                  rcases List.mem_append.mp hB with hBC | hBx
                  · exact hCq_ne B hBC
                  · rw [List.mem_singleton.mp hBx]; exact Finset.singleton_nonempty x)
                (descChain_append_singleton hCq_chain hxC) (by simp; omega)
                (by rw [← hLq_perm.length_eq]; exact hLq_len)
              have hstab_eq : (Finset.tupleProd ((C_q ++ [{x}]) ++ S₁.map ({·}))
                  (m + 2)).mulStabilizer = {1} := by
                rw [← Finset.tupleProd_perm hLq_perm]
                obtain ⟨a, ha⟩ := Finset.card_eq_one.mp htriv
                have hX_ne' : (Finset.tupleProd L_q (m + 2)).Nonempty := by
                  rw [← hLQ_eq, ← hXQ_eq]; exact hX₀_ne.image π
                have h1 := Finset.one_mem_mulStabilizer hX_ne'
                rw [ha] at h1 ⊢
                rw [(Finset.mem_singleton.mp h1).symm]
              dsimp only at ih_res
              rw [hstab_eq, Finset.card_singleton, mul_one] at ih_res
              exact ih_res
            · by_cases hall : ∀ y ∈ S_q, ∀ A ∈ C_q, y ∈ A
              · have hC_not_lt : ¬(C_q.length < m + 2) := fun hlt ↦ by
                  apply hC_all ⟨hlt, ?_⟩
                  have hSq_ne : S_q ≠ [] := by
                    intro hnil
                    simp only [L_q, hnil, List.map_nil, List.append_nil] at hlt_len
                    omega
                  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil S_q hSq_ne
                  exact ⟨y, hy, hall y hy⟩
                exact mulTuplePsi_chain_all_mem hk1 hCq_ne (by omega) hall htriv
              · push Not at hall
                obtain ⟨x, hxS, A, hAC, hxA⟩ := hall
                obtain ⟨S_pre, S_post, hSq_eq⟩ := List.append_of_mem hxS
                set S₁ := S_pre ++ S_post
                have hS₁_perm : S_q.Perm (x :: S₁) := hSq_eq ▸ List.perm_middle
                have hLq_perm : L_q.Perm (C_q ++ (x :: S₁).map ({·})) :=
                  List.Perm.append_left C_q (hS₁_perm.map _)
                rw [Finset.mulTuplePsi_perm hLq_perm, Finset.tupleProd_perm hLq_perm]
                obtain ⟨C_pre, C_post, A_p, hC_eq, hxAp, hpre⟩ :=
                  list_exists_first_not_mem x C_q ⟨A, hAC, hxA⟩
                set C' := C_pre ++ insert x A_p :: C_post
                set L' := C' ++ S₁.map ({·})
                set X'₀ := Finset.tupleProd L' (m + 2)
                have hC'_ne : ∀ B ∈ C', B.Nonempty := by
                  intro B hB
                  rw [hC_eq] at hCq_ne
                  rcases List.mem_append.mp hB with hB1 | hB2
                  · exact hCq_ne B (List.mem_append_left _ hB1)
                  · rcases List.mem_cons.mp hB2 with rfl | hB3
                    · exact Finset.insert_nonempty x A_p
                    · exact hCq_ne B (List.mem_append_right _ (List.mem_cons_of_mem A_p hB3))
                have hC'_chain : DescChain C' :=
                  descChain_replace_insert (hC_eq ▸ hCq_chain) hpre
                have hC'_len : C'.length ≤ m + 2 := by
                  have hlen : C'.length = C_q.length := by rw [hC_eq]; simp [C']
                  omega
                have hL'_len : m + 2 ≤ L'.length := by
                  have hlen := hLq_perm.length_eq
                  dsimp only [C', L']
                  rw [hC_eq] at hlen
                  simp only [List.length_append, List.length_cons, List.length_map] at hlen ⊢
                  omega
                have hih_res := ih_s S₁.length (by
                  have := hSq_eq ▸ hSq_len
                  simp only [List.length_append, List.length_cons] at this
                  simp only [S₁, List.length_append]; omega)
                  C' S₁ rfl hC'_ne hC'_chain hC'_len hL'_len
                have hL'_ne : ∀ B ∈ L', B.Nonempty := by
                  intro B hB
                  simp only [L', List.mem_append, List.mem_map] at hB
                  rcases hB with hBC | ⟨s, _, rfl⟩
                  · exact hC'_ne B hBC
                  · exact Finset.singleton_nonempty s
                have hX'₀_ne : X'₀.Nonempty := by
                  obtain ⟨g, hg⟩ := Finset.list_prod_nonempty fun B hB ↦
                    hL'_ne B ((List.take_sublist (m + 2) L').subset hB)
                  exact ⟨g, Finset.mem_tupleProd_iff.mpr
                    ⟨L'.take (m + 2), List.take_sublist _ _, List.length_take_of_le hL'_len, hg⟩⟩
                have hX'₀_sub :
                    X'₀ ⊆ Finset.tupleProd (C_q ++ (x :: S₁).map ({·})) (m + 2) := by
                  set R := (C_pre ++ C_post) ++ S₁.map ({·})
                  have hP1 : (C_q ++ (x :: S₁).map ({·})).Perm
                      (A_p :: ({x} : Finset (Q ⧸ H)) :: R) := by
                    rw [hC_eq]
                    simpa [R, List.map_cons] using
                      list_sublist_perm_of_append_cons C_pre C_post A_p
                        ({x} : Finset (Q ⧸ H)) (S₁.map ({·}))
                  have hP2 : L'.Perm (insert x A_p :: R) := List.perm_middle.append_right _
                  dsimp only [X'₀]
                  rw [Finset.tupleProd_perm hP1, Finset.tupleProd_perm hP2,
                    Finset.tupleProd_cons_singleton_succ]
                  exact Finset.subset_union_right
                have hdesc := mulTuplePsi_chain_descent
                  (#(Finset.tupleProd (C_q ++ (x :: S₁).map ({·})) (m + 2)) - #X'₀)
                  C_pre C_post A_p x S₁ X'₀ X'₀.mulStabilizer
                  (MulAction.stabilizer (Q ⧸ H) X'₀)
                  (fun r hr1 hr2 {R'} _ _ C₀ S₀ h1 h2 h3 h4 ↦ hIH_k r hr1 hr2 C₀ S₀ h1 h2 h3 h4)
                  (hC_eq ▸ hCq_ne) (hC_eq ▸ hCq_chain) (hC_eq ▸ hCq_len)
                  (by rw [← hC_eq, ← hLq_perm.length_eq]; exact hLq_len)
                  (by rw [← hC_eq, ← Finset.tupleProd_perm hLq_perm]; exact htriv) hxAp
                  (fun g ↦ Finset.mem_mulStabilizer_iff_mem_stabilizer hX'₀_ne)
                  Subset.rfl (hC_eq ▸ hX'₀_sub) (Finset.mul_mulStabilizer_eq_self hX'₀_ne)
                  hih_res (by rw [hC_eq])
                rw [hC_eq]
                exact hdesc

end SubproductChain

end Finset
