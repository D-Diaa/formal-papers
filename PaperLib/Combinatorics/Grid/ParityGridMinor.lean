module

public import PaperLib.Combinatorics.Grid.ParityGrid

/-!
# Odd-Minor Embeddings of Parity Handles and Parity Vortices into Universal Parity Grids

This module proves that for every $k \ge 1$, both the parity handle
`Combinatorics.Grid.parityHandle` $k$ and the parity vortex `Combinatorics.Grid.parityVortex` $k$
occur as odd minors of the universal parity grid `Combinatorics.Grid.universalParityGrid` $(3k)$,
together with the $k = 1$ specializations.

## Main declarations

* `Combinatorics.Grid.isOddMinor_parityHandle_universalParityGrid`,
  `Combinatorics.Grid.isOddMinor_parityHandle_universalParityGrid_one`: odd-minor embedding of
  `parityHandle k` into `universalParityGrid (3 * k)` for all $k \ge 1$ and at $k = 1$.
* `Combinatorics.Grid.isOddMinor_parityVortex_universalParityGrid`,
  `Combinatorics.Grid.isOddMinor_parityVortex_universalParityGrid_one`: odd-minor embedding of
  `parityVortex k` into `universalParityGrid (3 * k)` for all $k \ge 1$ and at $k = 1$.
-/

public section

namespace Combinatorics.Grid

/-! ### Odd-Minor Embeddings into `universalParityGrid (3 * k)` -/

section OddMinorEmbeddings

private lemma odd_path_model_to_odd_minor {W V ι : Type*}
    {H : SimpleGraph W} {G : SimpleGraph V}
    (embed : W → V) (hembed : Function.Injective embed)
    (src dst : ι → W) (paths : ι → List V) (region : ι → Set V)
    (hlen : ∀ a, 2 ≤ (paths a).length ∧ Even (paths a).length)
    (hhead : ∀ a, (paths a).head? = some (embed (src a)))
    (hlast : ∀ a, (paths a).getLast? = some (embed (dst a)))
    (hchain : ∀ a, (paths a).IsChain G.Adj)
    (hnodup : ∀ a, (paths a).Nodup)
    (hmem : ∀ a x, x ∈ paths a → x = embed (src a) ∨ x = embed (dst a) ∨ x ∈ region a)
    (havoid : ∀ a w, embed w ∉ region a)
    (hdisj : Pairwise (fun a₁ a₂ ↦ Disjoint (region a₁) (region a₂)))
    (hedges : ∀ ⦃u v : W⦄, H.Adj u v →
      G.Adj (embed u) (embed v) ∨ ∃ a, (src a = u ∧ dst a = v) ∨ (src a = v ∧ dst a = u)) :
    SimpleGraph.IsOddMinor H G := by
  classical
  let len : ι → ℕ := fun a ↦ (paths a).length - 1
  let vert : ι → ℕ → V := fun a i ↦ (paths a)[i]?.getD (embed (src a))
  have hlen_pos : ∀ a, 1 ≤ len a := fun a ↦ by have := (hlen a).1; dsimp only [len]; omega
  have hlen_odd : ∀ a, Odd (len a) := fun a ↦ by
    obtain ⟨_, m, hm⟩ := hlen a
    exact ⟨m - 1, by dsimp only [len]; omega⟩
  have hvert_lt : ∀ a i (hi : i < (paths a).length), vert a i = (paths a)[i] :=
    fun a i hi ↦ by simp [vert, hi]
  have hvert_zero : ∀ a, vert a 0 = embed (src a) := fun a ↦ by
    have h0 : 0 < (paths a).length := by have := (hlen a).1; omega
    obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp (hhead a)
    rw [hvert_lt a 0 h0]; simp [ht]
  have hvert_last : ∀ a, vert a (len a) = embed (dst a) := fun a ↦ by
    have h2 := (hlen a).1
    have hl : len a < (paths a).length := by dsimp only [len]; omega
    have hne : paths a ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hgl := hlast a
    rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem] at hgl
    rw [hvert_lt a (len a) hl]
    exact Option.some.inj hgl
  have hvert_adj : ∀ a i, i < len a → G.Adj (vert a i) (vert a (i + 1)) := fun a i hi ↦ by
    have hi1 : i + 1 < (paths a).length := by dsimp only [len] at hi; omega
    rw [hvert_lt a i (Nat.lt_of_succ_lt hi1), hvert_lt a (i + 1) hi1]
    exact List.isChain_iff_getElem.mp (hchain a) i hi1
  have hvert_inj : ∀ a {i j}, i < (paths a).length → j < (paths a).length →
      vert a i = vert a j → i = j := fun a {i j} hi hj heq ↦ by
    rw [hvert_lt a i hi, hvert_lt a j hj] at heq
    exact (hnodup a).getElem_inj_iff.mp heq
  let internal : ι → Set V := fun a ↦ { x | ∃ i, 0 < i ∧ i < len a ∧ vert a i = x }
  have hinternal_sub : ∀ a, internal a ⊆ region a := by
    rintro a x ⟨i, hi0, hilen, rfl⟩
    have hilt : i < (paths a).length := by dsimp only [len] at hilen; omega
    have h0lt : 0 < (paths a).length := by omega
    rcases hmem a _ (hvert_lt a i hilt ▸ List.getElem_mem hilt) with h1 | h2 | h3
    · rw [← hvert_zero a] at h1; have := hvert_inj a hilt h0lt h1; omega
    · rw [← hvert_last a] at h2
      have hlen_lt : len a < (paths a).length := by dsimp only [len]; omega
      have := hvert_inj a hilt hlen_lt h2; omega
    · exact h3
  have hinternal_avoid : ∀ a w, embed w ∉ internal a :=
    fun a w h ↦ havoid a w (hinternal_sub a h)
  have hinternal_disj : Pairwise (fun a₁ a₂ ↦ Disjoint (internal a₁) (internal a₂)) :=
    fun _ _ hne ↦ (hdisj hne).mono (hinternal_sub _) (hinternal_sub _)
  have huniq : ∀ {a₁ a₂ i₁ i₂}, 0 < i₁ → i₁ < len a₁ → 0 < i₂ → i₂ < len a₂ →
      vert a₁ i₁ = vert a₂ i₂ → a₁ = a₂ ∧ i₁ = i₂ := by
    intro a₁ a₂ i₁ i₂ h01 hl1 h02 hl2 heq
    have ha : a₁ = a₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (hinternal_disj hne)
        ⟨i₁, h01, hl1, rfl⟩ ⟨i₂, h02, hl2, heq.symm⟩
    subst ha
    exact ⟨rfl, hvert_inj a₁ (by dsimp only [len] at hl1; omega)
      (by dsimp only [len] at hl2; omega) heq⟩
  let B : W → Set V := fun u ↦ insert (embed u) (⋃ (a : ι) (_ : src a = u), internal a)
  let c : V → Bool := fun x ↦
    if h : ∃ a i, 0 < i ∧ i < len a ∧ vert a i = x then
      decide (Even h.choose_spec.choose)
    else true
  have hc_embed : ∀ w, c (embed w) = true := fun w ↦ by
    have hnot : ¬ ∃ a i, 0 < i ∧ i < len a ∧ vert a i = embed w := by
      rintro ⟨a, i, h1, h2, h3⟩; exact hinternal_avoid a w ⟨i, h1, h2, h3⟩
    simp [c, hnot]
  have hc_vert : ∀ a i, i < len a → c (vert a i) = decide (Even i) := fun a i hi ↦ by
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · simp [hvert_zero a, hc_embed]
    · have hex : ∃ a' j, 0 < j ∧ j < len a' ∧ vert a' j = vert a i := ⟨a, i, hipos, hi, rfl⟩
      simp only [c, hex, ↓reduceDIte]
      have hsp := hex.choose_spec.choose_spec
      rw [(huniq hsp.1 hsp.2.1 hipos hi hsp.2.2).2]
  refine ⟨B, c, fun u ↦ ⟨embed u, Set.mem_insert _ _⟩, ?_, ?_, ?_⟩
  · intro u
    rw [SimpleGraph.connected_iff]
    let u₀ : B u := ⟨embed u, Set.mem_insert _ _⟩
    have hreach : ∀ x : B u, ((G.cutSubgraph c).induce (B u)).Reachable u₀ x := by
      rintro ⟨x, hx⟩
      rcases Set.mem_insert_iff.mp hx with rfl | hx_u
      · exact SimpleGraph.Reachable.refl u₀
      · simp only [Set.mem_iUnion, exists_prop] at hx_u
        obtain ⟨a, ha_src, i, hi0, hilen, rfl⟩ := hx_u
        suffices ∀ k ≤ i, ∃ hk : vert a k ∈ B u,
            ((G.cutSubgraph c).induce (B u)).Reachable u₀ ⟨vert a k, hk⟩ from
          (this i le_rfl).2
        intro k hk
        induction k with
        | zero =>
          have hk0 : vert a 0 = embed u := by rw [hvert_zero a, ha_src]
          refine ⟨hk0 ▸ Set.mem_insert _ _, ?_⟩
          rw [show (⟨vert a 0, hk0 ▸ Set.mem_insert _ _⟩ : B u) = u₀ from Subtype.ext hk0]
        | succ k ih =>
          obtain ⟨hk_mem, hreach_k⟩ := ih (Nat.le_of_succ_le hk)
          have hk1_len : k + 1 < len a := lt_of_le_of_lt hk hilen
          have hk_len : k < len a := Nat.lt_of_succ_lt hk1_len
          have hk1_mem : vert a (k + 1) ∈ B u := Set.mem_insert_of_mem _ (by
            simp only [Set.mem_iUnion, exists_prop]
            exact ⟨a, ha_src, k + 1, Nat.succ_pos k, hk1_len, rfl⟩)
          have hadj : ((G.cutSubgraph c).induce (B u)).Adj
              ⟨vert a k, hk_mem⟩ ⟨vert a (k + 1), hk1_mem⟩ := by
            refine ⟨hvert_adj a k hk_len, ?_⟩
            change c (vert a k) ≠ c (vert a (k + 1))
            rw [hc_vert a k hk_len, hc_vert a (k + 1) hk1_len]
            by_cases he : Even k <;> simp [he, Nat.even_add_one]
          exact ⟨hk1_mem, hreach_k.trans hadj.reachable⟩
    exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y), ⟨u₀⟩⟩
  · intro u v huv
    rw [Set.disjoint_left]
    intro x hxu hxv
    rcases Set.mem_insert_iff.mp hxu with rfl | hxu'
    · rcases Set.mem_insert_iff.mp hxv with heq | hxv'
      · exact huv (hembed heq)
      · simp only [Set.mem_iUnion, exists_prop] at hxv'
        obtain ⟨a, _, hxmem⟩ := hxv'; exact hinternal_avoid a u hxmem
    · simp only [Set.mem_iUnion, exists_prop] at hxu'
      obtain ⟨a, hasrc, hxu_int⟩ := hxu'
      rcases Set.mem_insert_iff.mp hxv with rfl | hxv'
      · exact hinternal_avoid a v hxu_int
      · simp only [Set.mem_iUnion, exists_prop] at hxv'
        obtain ⟨a', ha'src, hxv_int⟩ := hxv'
        exact Set.disjoint_left.mp
          (hinternal_disj (fun h ↦ huv (hasrc.symm.trans ((congrArg src h).trans ha'src))))
          hxu_int hxv_int
  · have hterm : ∀ a, ∃ x ∈ B (src a), G.Adj x (embed (dst a)) ∧ c x = c (embed (dst a)) := by
      intro a
      have hp1 := hlen_pos a
      let idx := len a - 1
      have hidx_lt : idx < len a := by omega
      have hx_mem : vert a idx ∈ B (src a) := by
        rcases Nat.eq_zero_or_pos idx with h0 | hpos
        · rw [h0, hvert_zero a]; exact Set.mem_insert _ _
        · refine Set.mem_insert_of_mem _ ?_
          simp only [Set.mem_iUnion, exists_prop]
          exact ⟨a, rfl, idx, hpos, hidx_lt, rfl⟩
      have hy_eq : vert a (idx + 1) = embed (dst a) := by
        rw [show idx + 1 = len a by omega, hvert_last a]
      have heven_idx : Even idx := by
        obtain ⟨m, hm⟩ := hlen_odd a
        exact ⟨m, by dsimp [idx]; omega⟩
      refine ⟨vert a idx, hx_mem, hy_eq ▸ hvert_adj a idx hidx_lt, ?_⟩
      rw [hc_vert a idx hidx_lt, hc_embed (dst a)]; simp [heven_idx]
    intro u v hadj
    rcases hedges hadj with hdir | ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨embed u, Set.mem_insert _ _, embed v, Set.mem_insert _ _, hdir,
        by rw [hc_embed u, hc_embed v]⟩
    · obtain ⟨x, hx, hadj', hc'⟩ := hterm a
      exact ⟨x, hx, embed (dst a), Set.mem_insert _ _, hadj', hc'⟩
    · obtain ⟨y, hy, hadj', hc'⟩ := hterm a
      exact ⟨embed (dst a), Set.mem_insert _ _, y, hy, hadj'.symm, hc'.symm⟩

/-! #### Grid Keys, Coordinate Lifting, and Segment Helpers in `universalParityGrid (3 * k)` -/

private abbrev UGridV (k : ℕ) :=
  (Fin (2 * (3 * k)) × Fin (2 * (3 * k) + 1)) ⊕ Fin (3 * k)

private abbrev GridKey := (ℕ × ℕ) ⊕ ℕ

private def inKeyBounds (k : ℕ) : GridKey → Prop
  | .inl (r, c) => r < 2 * (3 * k) ∧ c < 2 * (3 * k) + 1
  | .inr idx => idx < 3 * k

private def keyPt (k : ℕ) (hk : 1 ≤ k) : GridKey → UGridV k
  | .inl (r, c) =>
      .inl (⟨r % (2 * (3 * k)), Nat.mod_lt _ (by omega)⟩,
        ⟨c % (2 * (3 * k) + 1), Nat.mod_lt _ (by omega)⟩)
  | .inr idx => .inr ⟨idx % (3 * k), Nat.mod_lt _ (by omega)⟩

private lemma keyPt_injOn {k : ℕ} (hk : 1 ≤ k) {a b : GridKey}
    (ha : inKeyBounds k a) (hb : inKeyBounds k b) (heq : keyPt k hk a = keyPt k hk b) :
    a = b := by
  rcases a with ⟨r₁, c₁⟩ | i₁ <;> rcases b with ⟨r₂, c₂⟩ | i₂ <;>
    simp only [keyPt, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, reduceCtorEq] at heq
  · rw [Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1,
      Nat.mod_eq_of_lt ha.2, Nat.mod_eq_of_lt hb.2] at heq
    exact congrArg Sum.inl (Prod.ext heq.1 heq.2)
  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at heq
    exact congrArg Sum.inr heq

private def KeyAdj (k : ℕ) : GridKey → GridKey → Prop
  | .inl (r₁, c₁), .inl (r₂, c₂) =>
      r₁ < 2 * (3 * k) ∧ r₂ < 2 * (3 * k) ∧
      c₁ < 2 * (3 * k) + 1 ∧ c₂ < 2 * (3 * k) + 1 ∧
      ((c₁ = c₂ ∧ (r₁ + 1 = r₂ ∨ r₂ + 1 = r₁)) ∨
        (r₁ = r₂ ∧ (c₁ + 1 = c₂ ∨ c₂ + 1 = c₁) ∧
          ¬ (Even r₁ ∧ ((c₁ = 3 * k - 1 ∧ c₂ = 3 * k) ∨ (c₁ = 3 * k ∧ c₂ = 3 * k - 1)))))
  | .inl (r, c), .inr idx => r = 2 * idx ∧ idx < 3 * k ∧ (c = 3 * k - 1 ∨ c = 3 * k)
  | .inr idx, .inl (r, c) => r = 2 * idx ∧ idx < 3 * k ∧ (c = 3 * k - 1 ∨ c = 3 * k)
  | .inr _, .inr _ => False

private lemma adj_keyPt {k : ℕ} (hk : 1 ≤ k) {a b : GridKey} (h : KeyAdj k a b) :
    (universalParityGrid (3 * k)).Adj (keyPt k hk a) (keyPt k hk b) := by
  rcases a with ⟨r₁, c₁⟩ | i <;> rcases b with ⟨r₂, c₂⟩ | j
  · obtain ⟨hr₁, hr₂, hc₁, hc₂, (⟨rfl, hs⟩ | ⟨rfl, hs, hn⟩)⟩ := h
    · rw [keyPt, keyPt, universalParityGrid_adj_inl_inl, rectGridGraph_adj_iff]
      refine ⟨Or.inr ⟨by simp [Nat.mod_eq_of_lt hc₁], ?_⟩, ?_⟩
      · simp only [Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂]; exact hs
      · rintro ⟨h1, _⟩
        simp only [Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at h1
        omega
    · rw [keyPt, keyPt, universalParityGrid_adj_inl_inl, rectGridGraph_adj_iff]
      refine ⟨Or.inl ⟨by simp [Nat.mod_eq_of_lt hr₁], ?_⟩, ?_⟩
      · simp only [Nat.mod_eq_of_lt hc₁, Nat.mod_eq_of_lt hc₂]; exact hs
      · rintro ⟨_, i, hi, hc⟩
        simp only [Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hc₁, Nat.mod_eq_of_lt hc₂] at hi hc
        exact hn ⟨⟨i.1, by omega⟩, hc⟩
  · obtain ⟨hr, hj, hc⟩ := h
    simp only [keyPt, universalParityGrid_adj_inl_inr,
      Nat.mod_eq_of_lt (by omega : r₁ < 2 * (3 * k)),
      Nat.mod_eq_of_lt (by omega : c₁ < 2 * (3 * k) + 1), Nat.mod_eq_of_lt hj]
    exact ⟨hr, hc⟩
  · obtain ⟨hr, hi, hc⟩ := h
    simp only [keyPt, universalParityGrid_adj_inr_inl,
      Nat.mod_eq_of_lt (by omega : r₂ < 2 * (3 * k)),
      Nat.mod_eq_of_lt (by omega : c₂ < 2 * (3 * k) + 1), Nat.mod_eq_of_lt hi]
    exact ⟨hr, hc⟩
  · exact False.elim h

private lemma odd_key_model_to_odd_minor {W ι : Type*}
    {H : SimpleGraph W} {k : ℕ} (hk : 1 ≤ k)
    (embedKey : W → GridKey) (hembed_b : ∀ w, inKeyBounds k (embedKey w))
    (hembed_inj : Function.Injective embedKey)
    (src dst : ι → W) (keys : ι → List GridKey) (region : ι → Set GridKey)
    (hlen : ∀ a, 2 ≤ (keys a).length ∧ Even (keys a).length)
    (hhead : ∀ a, (keys a).head? = some (embedKey (src a)))
    (hlast : ∀ a, (keys a).getLast? = some (embedKey (dst a)))
    (hchain : ∀ a, (keys a).IsChain (KeyAdj k))
    (hnodup : ∀ a, (keys a).Nodup)
    (hmem : ∀ a x, x ∈ keys a →
      x = embedKey (src a) ∨ x = embedKey (dst a) ∨ x ∈ region a)
    (hreg_b : ∀ a x, x ∈ region a → inKeyBounds k x)
    (havoid : ∀ a w, embedKey w ∉ region a)
    (hdisj : Pairwise (fun a₁ a₂ ↦ Disjoint (region a₁) (region a₂)))
    (hedges : ∀ ⦃u v : W⦄, H.Adj u v →
      (universalParityGrid (3 * k)).Adj
        (keyPt k hk (embedKey u)) (keyPt k hk (embedKey v)) ∨
        ∃ a, (src a = u ∧ dst a = v) ∨ (src a = v ∧ dst a = u)) :
    SimpleGraph.IsOddMinor H (universalParityGrid (3 * k)) := by
  let embed : W → UGridV k := fun w ↦ keyPt k hk (embedKey w)
  have hembed : Function.Injective embed := fun u v h ↦
    hembed_inj (keyPt_injOn hk (hembed_b u) (hembed_b v) h)
  refine odd_path_model_to_odd_minor embed hembed src dst
    (fun a ↦ (keys a).map (keyPt k hk)) (fun a ↦ keyPt k hk '' region a)
    (fun a ↦ by simpa using hlen a)
    (fun a ↦ by simp [embed, List.head?_map, hhead a])
    (fun a ↦ by simp [embed, List.getLast?_map, hlast a])
    (fun a ↦ ?_) (fun a ↦ ?_) (fun a y hy ↦ ?_) (fun a w ⟨x, hx, heq⟩ ↦ ?_)
    (fun a₁ a₂ hne ↦ ?_) hedges
  · have hc := hchain a
    rw [List.isChain_iff_getElem] at hc ⊢
    intro i hi; simp only [List.length_map] at hi; simp only [List.getElem_map]
    exact adj_keyPt hk (hc i hi)
  · refine (hnodup a).map_on fun x₁ hx₁ x₂ hx₂ heq ↦ ?_
    have hb : ∀ x ∈ keys a, inKeyBounds k x := fun x hx ↦ by
      rcases hmem a x hx with rfl | rfl | hx'
      · exact hembed_b (src a)
      · exact hembed_b (dst a)
      · exact hreg_b a x hx'
    exact keyPt_injOn hk (hb x₁ hx₁) (hb x₂ hx₂) heq
  · simp only [List.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy
    rcases hmem a x hx with h1 | h2 | h3
    · exact Or.inl (congrArg (keyPt k hk) h1)
    · exact Or.inr (Or.inl (congrArg (keyPt k hk) h2))
    · exact Or.inr (Or.inr ⟨x, h3, rfl⟩)
  · obtain rfl := keyPt_injOn hk (hreg_b a x hx) (hembed_b w) heq; exact havoid a w hx
  · dsimp only; rw [Set.disjoint_left]
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
    obtain rfl := keyPt_injOn hk (hreg_b a₂ x₂ hx₂) (hreg_b a₁ x₁ hx₁) heq
    exact Set.disjoint_left.mp (hdisj hne) hx₁ hx₂

private lemma range_map_head? {α : Type*} (n : ℕ) (f : ℕ → α) :
    ((List.range (n + 1)).map f).head? = some (f 0) := by
  simp [List.range_succ_eq_map]

private lemma range_map_getLast? {α : Type*} (n : ℕ) (f : ℕ → α) :
    ((List.range (n + 1)).map f).getLast? = some (f n) := by
  have hne : (List.range (n + 1)).map f ≠ [] := by simp
  rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]; simp

private lemma map_range_isChain {k n : ℕ} (f : ℕ → GridKey)
    (hf : ∀ i < n, KeyAdj k (f i) (f (i + 1))) :
    ((List.range (n + 1)).map f).IsChain (KeyAdj k) := by
  rw [List.isChain_iff_getElem]
  intro i hi; simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range]; exact hf i (by omega)

private lemma isChain_append_of_adj' {V : Type*} {R : V → V → Prop} {L₁ L₂ : List V}
    (a b : V) (h₁ : L₁.IsChain R) (h₂ : L₂.IsChain R)
    (ha : L₁.getLast? = some a) (hb : L₂.head? = some b) (hab : R a b) :
    (L₁ ++ L₂).IsChain R :=
  List.isChain_append.mpr ⟨h₁, h₂, fun _ ha' _ hb' ↦
    Option.some.inj (ha'.symm.trans ha) ▸ Option.some.inj (hb'.symm.trans hb) ▸ hab⟩

private def hKeyUp (r c₁ c₂ : ℕ) : List GridKey :=
  (List.range (c₂ - c₁ + 1)).map (fun d ↦ .inl (r, c₁ + d))

private def hKeyDown (r c₁ c₂ : ℕ) : List GridKey :=
  (List.range (c₁ - c₂ + 1)).map (fun d ↦ .inl (r, c₁ - d))

private def vKeyDown (c r₁ r₂ : ℕ) : List GridKey :=
  (List.range (r₂ - r₁ + 1)).map (fun d ↦ .inl (r₁ + d, c))

private def vKeyUp (c r₁ r₂ : ℕ) : List GridKey :=
  (List.range (r₁ - r₂ + 1)).map (fun d ↦ .inl (r₁ - d, c))

private lemma gridKey_inl_ne {a₁ b₁ a₂ b₂ : ℕ} {x y : GridKey}
    (h1 : x = .inl (a₁, b₁)) (h2 : y = .inl (a₂, b₂)) (hne : a₁ ≠ a₂ ∨ b₁ ≠ b₂) :
    x ≠ y := by
  intro heq; rw [h1, h2] at heq; simp only [Sum.inl.injEq, Prod.mk.injEq] at heq; omega

private lemma hKeyUp_head? (r c₁ c₂ : ℕ) : (hKeyUp r c₁ c₂).head? = some (.inl (r, c₁)) := by
  dsimp only [hKeyUp]; rw [range_map_head?]; simp

private lemma hKeyUp_getLast? {r c₁ c₂ : ℕ} (h : c₁ ≤ c₂) :
    (hKeyUp r c₁ c₂).getLast? = some (.inl (r, c₂)) := by
  dsimp only [hKeyUp]; rw [range_map_getLast?]; simp; omega

private lemma hKeyDown_head? (r c₁ c₂ : ℕ) :
    (hKeyDown r c₁ c₂).head? = some (.inl (r, c₁)) := by
  dsimp only [hKeyDown]; rw [range_map_head?]; simp

private lemma hKeyDown_getLast? {r c₁ c₂ : ℕ} (h : c₂ ≤ c₁) :
    (hKeyDown r c₁ c₂).getLast? = some (.inl (r, c₂)) := by
  dsimp only [hKeyDown]; rw [range_map_getLast?]; simp; omega

private lemma vKeyDown_head? (c r₁ r₂ : ℕ) :
    (vKeyDown c r₁ r₂).head? = some (.inl (r₁, c)) := by
  dsimp only [vKeyDown]; rw [range_map_head?]; simp

private lemma vKeyDown_getLast? {c r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    (vKeyDown c r₁ r₂).getLast? = some (.inl (r₂, c)) := by
  dsimp only [vKeyDown]; rw [range_map_getLast?]; simp; omega

private lemma vKeyUp_head? (c r₁ r₂ : ℕ) : (vKeyUp c r₁ r₂).head? = some (.inl (r₁, c)) := by
  dsimp only [vKeyUp]; rw [range_map_head?]; simp

private lemma vKeyUp_getLast? {c r₁ r₂ : ℕ} (h : r₂ ≤ r₁) :
    (vKeyUp c r₁ r₂).getLast? = some (.inl (r₂, c)) := by
  dsimp only [vKeyUp]; rw [range_map_getLast?]; simp; omega

private lemma mem_hKeyUp {r c₁ c₂ : ℕ} {x : GridKey} (h : c₁ ≤ c₂)
    (hx : x ∈ hKeyUp r c₁ c₂) : ∃ c, c₁ ≤ c ∧ c ≤ c₂ ∧ x = .inl (r, c) := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
  rw [List.mem_range] at hd; exact ⟨c₁ + d, by omega, by omega, rfl⟩

private lemma mem_hKeyDown {r c₁ c₂ : ℕ} {x : GridKey} (h : c₂ ≤ c₁)
    (hx : x ∈ hKeyDown r c₁ c₂) : ∃ c, c₂ ≤ c ∧ c ≤ c₁ ∧ x = .inl (r, c) := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
  rw [List.mem_range] at hd; exact ⟨c₁ - d, by omega, by omega, rfl⟩

private lemma mem_vKeyDown {c r₁ r₂ : ℕ} {x : GridKey} (h : r₁ ≤ r₂)
    (hx : x ∈ vKeyDown c r₁ r₂) : ∃ r, r₁ ≤ r ∧ r ≤ r₂ ∧ x = .inl (r, c) := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
  rw [List.mem_range] at hd; exact ⟨r₁ + d, by omega, by omega, rfl⟩

private lemma mem_vKeyUp {c r₁ r₂ : ℕ} {x : GridKey} (h : r₂ ≤ r₁)
    (hx : x ∈ vKeyUp c r₁ r₂) : ∃ r, r₂ ≤ r ∧ r ≤ r₁ ∧ x = .inl (r, c) := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
  rw [List.mem_range] at hd; exact ⟨r₁ - d, by omega, by omega, rfl⟩

private lemma hKeyUp_nodup (r c₁ c₂ : ℕ) : (hKeyUp r c₁ c₂).Nodup :=
  List.nodup_range.map_on (fun _ _ _ _ h ↦ by simp at h; omega)

private lemma hKeyDown_nodup {c₁ c₂ : ℕ} (r : ℕ) (hle : c₂ ≤ c₁) : (hKeyDown r c₁ c₂).Nodup :=
  List.nodup_range.map_on (fun _ hd₁ _ hd₂ h ↦ by
    simp only [List.mem_range, Sum.inl.injEq, Prod.mk.injEq] at hd₁ hd₂ h; omega)

private lemma vKeyDown_nodup (c r₁ r₂ : ℕ) : (vKeyDown c r₁ r₂).Nodup :=
  List.nodup_range.map_on (fun _ _ _ _ h ↦ by simp at h; omega)

private lemma vKeyUp_nodup {r₁ r₂ : ℕ} (c : ℕ) (hle : r₂ ≤ r₁) : (vKeyUp c r₁ r₂).Nodup :=
  List.nodup_range.map_on (fun _ hd₁ _ hd₂ h ↦ by
    simp only [List.mem_range, Sum.inl.injEq, Prod.mk.injEq] at hd₁ hd₂ h; omega)

private lemma hKeyUp_isChain {k : ℕ} (r c₁ c₂ : ℕ)
    (hr : r < 2 * (3 * k)) (hc₂ : c₂ < 2 * (3 * k) + 1) (havoid : c₂ ≤ 3 * k - 1 ∨ 3 * k ≤ c₁) :
    (hKeyUp r c₁ c₂).IsChain (KeyAdj k) :=
  map_range_isChain _ fun _ _ ↦ ⟨hr, hr, by omega, by omega,
    Or.inr ⟨rfl, Or.inl (by omega), fun ⟨_, _⟩ ↦ by rcases havoid with h | h <;> omega⟩⟩

private lemma hKeyDown_isChain {k : ℕ} (r c₁ c₂ : ℕ)
    (hr : r < 2 * (3 * k)) (hc₁ : c₁ < 2 * (3 * k) + 1) (havoid : c₁ ≤ 3 * k - 1 ∨ 3 * k ≤ c₂) :
    (hKeyDown r c₁ c₂).IsChain (KeyAdj k) :=
  map_range_isChain _ fun _ _ ↦ ⟨hr, hr, by omega, by omega,
    Or.inr ⟨rfl, Or.inr (by omega), fun ⟨_, _⟩ ↦ by rcases havoid with h | h <;> omega⟩⟩

private lemma vKeyDown_isChain {k : ℕ} (c r₁ r₂ : ℕ)
    (hc : c < 2 * (3 * k) + 1) (hr₂ : r₂ < 2 * (3 * k)) :
    (vKeyDown c r₁ r₂).IsChain (KeyAdj k) :=
  map_range_isChain _ fun _ _ ↦ ⟨by omega, by omega, hc, hc, Or.inl ⟨rfl, Or.inl rfl⟩⟩

private lemma vKeyUp_isChain {k : ℕ} (c r₁ r₂ : ℕ)
    (hc : c < 2 * (3 * k) + 1) (hr₁ : r₁ < 2 * (3 * k)) :
    (vKeyUp c r₁ r₂).IsChain (KeyAdj k) :=
  map_range_isChain _ fun _ _ ↦ ⟨by omega, by omega, hc, hc, Or.inl ⟨rfl, Or.inr (by omega)⟩⟩

/-! #### Concentric Embedding and Wrap-Around Path -/

private def gridEmbedKey (k : ℕ) (u : Fin k × Fin (4 * k)) : GridKey :=
  .inl (k + u.2.1, 4 * k - u.1.1)

private lemma gridEmbedKey_bounds (k : ℕ) (u : Fin k × Fin (4 * k)) :
    inKeyBounds k (gridEmbedKey k u) := by
  have := u.1.isLt; have := u.2.isLt; exact ⟨by omega, by omega⟩

private lemma gridEmbedKey_injective (k : ℕ) : Function.Injective (gridEmbedKey k) := by
  intro u v h
  simp only [gridEmbedKey, Sum.inl.injEq, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext (by have := u.1.isLt; have := v.1.isLt; omega)) (Fin.ext (by omega))

private lemma adj_gridEmbed_radial {k : ℕ} (hk : 1 ≤ k) {u v : Fin k × Fin (4 * k)}
    (hp : (SimpleGraph.pathGraph k).Adj u.1 v.1) (h2 : u.2 = v.2) :
    (universalParityGrid (3 * k)).Adj
      (keyPt k hk (gridEmbedKey k u)) (keyPt k hk (gridEmbedKey k v)) := by
  rw [SimpleGraph.pathGraph_adj] at hp
  have := u.1.isLt; have := u.2.isLt; have := v.1.isLt
  exact adj_keyPt hk ⟨by omega, by omega, by omega, by omega,
    Or.inr ⟨by simp [h2], by omega, fun ⟨_, _⟩ ↦ by omega⟩⟩

private lemma adj_gridEmbed_concentric_of_succ {k : ℕ} (hk : 1 ≤ k)
    {r : Fin k} {j₁ j₂ : Fin (4 * k)} (hstep : j₁.1 + 1 = j₂.1) :
    (universalParityGrid (3 * k)).Adj
      (keyPt k hk (gridEmbedKey k (r, j₁))) (keyPt k hk (gridEmbedKey k (r, j₂))) := by
  have := r.isLt; have := j₁.isLt; have := j₂.isLt
  dsimp only [gridEmbedKey]
  exact adj_keyPt hk ⟨by omega, by omega, by omega, by omega, Or.inl ⟨rfl, Or.inl (by omega)⟩⟩

private def inShell (k m row col : ℕ) : Prop :=
  m ≤ row ∧ row ≤ 6 * k - 1 - m ∧ 3 * k + 1 + m ≤ col ∧ col ≤ 6 * k - m ∧
    (row = m ∨ row = 6 * k - 1 - m ∨ col = 3 * k + 1 + m ∨ col = 6 * k - m)

private lemma inShell_unique {k m₁ m₂ row col : ℕ} (hm₁ : m₁ < k) (hm₂ : m₂ < k)
    (h₁ : inShell k m₁ row col) (h₂ : inShell k m₂ row col) : m₁ = m₂ := by
  rcases Nat.lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · rcases h₁ with ⟨_, _, _, _, ha | hb | hc | hd⟩ <;> rcases h₂ with ⟨_, _, _, _, _⟩ <;> omega
  · rfl
  · rcases h₂ with ⟨_, _, _, _, ha | hb | hc | hd⟩ <;> rcases h₁ with ⟨_, _, _, _, _⟩ <;> omega

/-- Wrap-around key path for concentric ring `r` along the shell at offset `m = k - 1 - r`.
Its vertex count is `14 * k - 2 - 8 * m = 2 * (7 * k - 1 - 4 * m)` (even, as proved in
`wrapKeys_length`). -/
private def wrapKeys (k : ℕ) (r : Fin k) : List GridKey :=
  let m := k - 1 - r.1; let b := 6 * k - 1 - m; let l := 3 * k + 1 + m; let rt := 6 * k - m
  vKeyDown l (5 * k - 1) b ++ hKeyUp b (l + 1) rt ++
    vKeyUp rt (b - 1) m ++ hKeyDown m (rt - 1) l ++ vKeyDown l (m + 1) k

private def inWrapKey (k : ℕ) (r : Fin k) : Set GridKey :=
  { x | match x with
    | .inl (row, col) => row < 2 * (3 * k) ∧ col < 2 * (3 * k) + 1 ∧
        inShell k (k - 1 - r.1) row col ∧
        ¬ (col = 3 * k + 1 + (k - 1 - r.1) ∧ k ≤ row ∧ row ≤ 5 * k - 1)
    | .inr _ => False }

private lemma wrapKeys_length {k : ℕ} (hk : 1 ≤ k) (r : Fin k) :
    2 ≤ (wrapKeys k r).length ∧ Even (wrapKeys k r).length := by
  dsimp only [wrapKeys, vKeyDown, hKeyUp, vKeyUp, hKeyDown]
  simp only [List.length_append, List.length_map, List.length_range]
  have := r.isLt; exact ⟨by omega, ⟨7 * k - 1 - 4 * (k - 1 - r.1), by omega⟩⟩

private lemma wrapKeys_head? {k : ℕ} (hk : 1 ≤ k) (r : Fin k) :
    (wrapKeys k r).head? = some (gridEmbedKey k (r, ⟨4 * k - 1, by omega⟩)) := by
  dsimp only [wrapKeys, gridEmbedKey]
  rw [List.append_assoc, List.append_assoc, List.append_assoc,
    List.head?_append_of_ne_nil _ (by simp [vKeyDown]), vKeyDown_head?]
  simp; omega

private lemma wrapKeys_getLast? {k : ℕ} (hk : 1 ≤ k) (r : Fin k) :
    (wrapKeys k r).getLast? = some (gridEmbedKey k (r, ⟨0, by omega⟩)) := by
  dsimp only [wrapKeys, gridEmbedKey]
  rw [List.getLast?_append_of_ne_nil _ (by simp [vKeyDown]), vKeyDown_getLast? (by omega)]
  have := r.isLt; simp; omega

private lemma wrapKeys_isChain {k : ℕ} (hk : 1 ≤ k) (r : Fin k) :
    (wrapKeys k r).IsChain (KeyAdj k) := by
  have hr := r.isLt
  let m := k - 1 - r.1; let b := 6 * k - 1 - m; let l := 3 * k + 1 + m; let rt := 6 * k - m
  have h12 : (vKeyDown l (5 * k - 1) b ++ hKeyUp b (l + 1) rt).IsChain (KeyAdj k) :=
    isChain_append_of_adj' (.inl (b, l)) (.inl (b, l + 1))
      (vKeyDown_isChain l _ b (by omega) (by omega))
      (hKeyUp_isChain b _ rt (by omega) (by omega) (Or.inr (by omega)))
      (vKeyDown_getLast? (by omega)) (hKeyUp_head? _ _ _)
      ⟨by omega, by omega, by omega, by omega,
        Or.inr ⟨rfl, Or.inl rfl, fun ⟨_, _⟩ ↦ by omega⟩⟩
  have h123 : ((vKeyDown l (5 * k - 1) b ++ hKeyUp b (l + 1) rt) ++
      vKeyUp rt (b - 1) m).IsChain (KeyAdj k) :=
    isChain_append_of_adj' (.inl (b, rt)) (.inl (b - 1, rt))
      h12 (vKeyUp_isChain rt _ m (by omega) (by omega))
      (by rw [List.getLast?_append_of_ne_nil _ (by simp [hKeyUp])]
          exact hKeyUp_getLast? (by omega))
      (vKeyUp_head? _ _ _)
      ⟨by omega, by omega, by omega, by omega, Or.inl ⟨rfl, Or.inr (by omega)⟩⟩
  have h1234 : (((vKeyDown l (5 * k - 1) b ++ hKeyUp b (l + 1) rt) ++
      vKeyUp rt (b - 1) m) ++ hKeyDown m (rt - 1) l).IsChain (KeyAdj k) :=
    isChain_append_of_adj' (.inl (m, rt)) (.inl (m, rt - 1))
      h123 (hKeyDown_isChain m _ l (by omega) (by omega) (Or.inr (by omega)))
      (by rw [List.getLast?_append_of_ne_nil _ (by simp [vKeyUp])]
          exact vKeyUp_getLast? (by omega))
      (hKeyDown_head? _ _ _)
      ⟨by omega, by omega, by omega, by omega,
        Or.inr ⟨rfl, Or.inr (by omega), fun ⟨_, _⟩ ↦ by omega⟩⟩
  exact isChain_append_of_adj' (.inl (m, l)) (.inl (m + 1, l))
    h1234 (vKeyDown_isChain l _ k (by omega) (by omega))
    (by rw [List.getLast?_append_of_ne_nil _ (by simp [hKeyDown])]
        exact hKeyDown_getLast? (by omega))
    (vKeyDown_head? _ _ _)
    ⟨by omega, by omega, by omega, by omega, Or.inl ⟨rfl, Or.inl rfl⟩⟩

private lemma wrapKeys_nodup {k : ℕ} (hk : 1 ≤ k) (r : Fin k) : (wrapKeys k r).Nodup := by
  have hr := r.isLt
  let m := k - 1 - r.1; let b := 6 * k - 1 - m; let l := 3 * k + 1 + m; let rt := 6 * k - m
  change (vKeyDown l (5 * k - 1) b ++ hKeyUp b (l + 1) rt ++
    vKeyUp rt (b - 1) m ++ hKeyDown m (rt - 1) l ++ vKeyDown l (m + 1) k).Nodup
  rw [List.nodup_append, List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨⟨⟨vKeyDown_nodup _ _ _, hKeyUp_nodup _ _ _, ?_⟩,
    vKeyUp_nodup _ (by omega), ?_⟩, hKeyDown_nodup _ (by omega), ?_⟩, vKeyDown_nodup _ _ _, ?_⟩
  · intro x hx y hy heq
    obtain ⟨r₁, _, _, h1⟩ := mem_vKeyDown (by omega) hx
    obtain ⟨c₂, _, _, h2⟩ := mem_hKeyUp (by omega) hy
    exact gridKey_inl_ne h1 h2 (Or.inr (by omega)) heq
  · intro x hx y hy heq
    obtain ⟨r₂, _, _, h2⟩ := mem_vKeyUp (by omega) hy
    simp only [List.mem_append] at hx
    rcases hx with hx1 | hx2
    · obtain ⟨r₁, _, _, h1⟩ := mem_vKeyDown (by omega) hx1
      exact gridKey_inl_ne h1 h2 (Or.inr (by omega)) heq
    · obtain ⟨c₁, _, _, h1⟩ := mem_hKeyUp (by omega) hx2
      exact gridKey_inl_ne h1 h2 (Or.inl (by omega)) heq
  · intro x hx y hy heq
    obtain ⟨c₂, _, _, h2⟩ := mem_hKeyDown (by omega) hy
    simp only [List.mem_append] at hx
    rcases hx with (hx1 | hx2) | hx3
    · obtain ⟨r₁, _, _, h1⟩ := mem_vKeyDown (by omega) hx1
      exact gridKey_inl_ne h1 h2 (Or.inl (by omega)) heq
    · obtain ⟨c₁, _, _, h1⟩ := mem_hKeyUp (by omega) hx2
      exact gridKey_inl_ne h1 h2 (Or.inl (by omega)) heq
    · obtain ⟨r₁, _, _, h1⟩ := mem_vKeyUp (by omega) hx3
      exact gridKey_inl_ne h1 h2 (Or.inr (by omega)) heq
  · intro x hx y hy heq
    obtain ⟨r₂, _, _, h2⟩ := mem_vKeyDown (by omega) hy
    simp only [List.mem_append] at hx
    rcases hx with ((hx1 | hx2) | hx3) | hx4
    · obtain ⟨r₁, _, _, h1⟩ := mem_vKeyDown (by omega) hx1
      exact gridKey_inl_ne h1 h2 (Or.inl (by omega)) heq
    · obtain ⟨c₁, _, _, h1⟩ := mem_hKeyUp (by omega) hx2
      exact gridKey_inl_ne h1 h2 (Or.inl (by omega)) heq
    · obtain ⟨r₁, _, _, h1⟩ := mem_vKeyUp (by omega) hx3
      exact gridKey_inl_ne h1 h2 (Or.inr (by omega)) heq
    · obtain ⟨c₁, _, _, h1⟩ := mem_hKeyDown (by omega) hx4
      exact gridKey_inl_ne h1 h2 (Or.inl (by omega)) heq

private lemma wrapKeys_mem {k : ℕ} (hk : 1 ≤ k) (r : Fin k) {x : GridKey}
    (hx : x ∈ wrapKeys k r) :
    x = gridEmbedKey k (r, ⟨4 * k - 1, by omega⟩) ∨
      x = gridEmbedKey k (r, ⟨0, by omega⟩) ∨ x ∈ inWrapKey k r := by
  have hr := r.isLt
  dsimp only [wrapKeys, vKeyDown, hKeyUp, vKeyUp, hKeyDown] at hx
  simp only [List.mem_append, List.mem_map, List.mem_range] at hx
  rcases hx with (((⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩) |
      ⟨d, hd, rfl⟩
  · by_cases h0 : d = 0
    · left; subst h0; simp [gridEmbedKey]; omega
    · exact Or.inr (Or.inr ⟨by omega, by omega,
        ⟨by omega, by omega, by omega, by omega, Or.inr (Or.inr (Or.inl rfl))⟩,
        fun ⟨_, _, _⟩ ↦ by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega,
      ⟨by omega, by omega, by omega, by omega, Or.inr (Or.inl rfl)⟩,
      fun ⟨_, _, _⟩ ↦ by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega,
      ⟨by omega, by omega, by omega, by omega, Or.inr (Or.inr (Or.inr rfl))⟩,
      fun ⟨_, _, _⟩ ↦ by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega,
      ⟨by omega, by omega, by omega, by omega, Or.inl rfl⟩, fun ⟨_, _, _⟩ ↦ by omega⟩)
  · by_cases hlast : (k - 1 - r.1) + 1 + d = k
    · right; left; simp [gridEmbedKey]; omega
    · exact Or.inr (Or.inr ⟨by omega, by omega,
        ⟨by omega, by omega, by omega, by omega, Or.inr (Or.inr (Or.inl rfl))⟩,
        fun ⟨_, _, _⟩ ↦ by omega⟩)

private lemma inWrapKey_bounds {k : ℕ} (r : Fin k) {x : GridKey} (hx : x ∈ inWrapKey k r) :
    inKeyBounds k x :=
  match x with | .inl _ => ⟨hx.1, hx.2.1⟩ | .inr _ => False.elim hx

private lemma gridEmbedKey_not_mem_inWrapKey {k : ℕ} (hk : 1 ≤ k) (r : Fin k)
    (u : Fin k × Fin (4 * k)) : gridEmbedKey k u ∉ inWrapKey k r := by
  dsimp only [gridEmbedKey, inWrapKey, inShell, Set.mem_ofPred_eq]
  rintro ⟨_, _, ⟨_, _, _, _, ha | hb | hc | hd⟩, hnot⟩
  · have := u.2.isLt; omega
  · have := u.2.isLt; have := r.isLt; omega
  · have := u.2.isLt; exact hnot ⟨hc, by omega, by omega⟩
  · have := u.1.isLt; have := r.isLt; omega

private lemma pairwise_disjoint_inWrapKey {k : ℕ} :
    Pairwise (fun r₁ r₂ : Fin k ↦ Disjoint (inWrapKey k r₁) (inWrapKey k r₂)) := by
  intro r₁ r₂ hne; rw [Set.disjoint_left]; rintro (⟨_, _⟩ | _) h1 h2
  · have hm := inShell_unique (by have := r₁.isLt; omega) (by have := r₂.isLt; omega)
      h1.2.2.1 h2.2.2.1
    exact hne (Fin.ext (by have := r₁.isLt; have := r₂.isLt; omega))
  · exact False.elim h1

/-! #### Parity Handle Chord Paths -/

private def handleMidKeys (k iv : ℕ) : List GridKey :=
  let rtop := k + 2 * iv + 1; let rbot := 5 * k - 2 - 2 * iv
  hKeyDown rtop (3 * k - 1) iv ++ vKeyDown iv (rtop + 1) rbot ++ hKeyUp rbot (iv + 1) (3 * k - 1)

private def handleP1 (k iv : ℕ) : List GridKey :=
  let rtop := k + 2 * iv + 1
  if Even k then
    [.inl (k + 2 * iv, 3 * k + 1), .inl (k + 2 * iv, 3 * k), .inl (rtop, 3 * k)]
  else
    [.inl (k + 2 * iv, 3 * k + 1), .inl (k + 2 * iv, 3 * k), .inl (rtop, 3 * k), .inr (rtop / 2)]

private def handleP5 (k iv : ℕ) : List GridKey :=
  let rbot := 5 * k - 2 - 2 * iv
  if Even k then [.inr (rbot / 2), .inl (rbot, 3 * k), .inl (rbot, 3 * k + 1)]
  else [.inl (rbot, 3 * k), .inl (rbot, 3 * k + 1)]

private def handleKeys (k : ℕ) (i : Fin k) : List GridKey :=
  handleP1 k i.1 ++ handleMidKeys k i.1 ++ handleP5 k i.1

private def inHandleKey (k : ℕ) (i : Fin k) : Set GridKey :=
  { x | match x with
    | .inl (r, c) => r < 2 * (3 * k) ∧ c ≤ 3 * k ∧
        ((k + 2 * i.1 ≤ r ∧ r ≤ k + 2 * i.1 + 1 ∧ i.1 ≤ c) ∨
          (r = 5 * k - 2 - 2 * i.1 ∧ i.1 ≤ c) ∨
          (c = i.1 ∧ k + 2 * i.1 + 1 ≤ r ∧ r ≤ 5 * k - 2 - 2 * i.1))
    | .inr idx => idx < 3 * k ∧ (2 * idx = k + 2 * i.1 + 1 ∨ 2 * idx = 5 * k - 2 - 2 * i.1) }

private lemma handleMidKeys_isChain {k iv : ℕ} (hk : 1 ≤ k) (hi : iv < k) :
    (handleMidKeys k iv).IsChain (KeyAdj k) := by
  let rtop := k + 2 * iv + 1; let rbot := 5 * k - 2 - 2 * iv
  have h23 : (hKeyDown rtop (3 * k - 1) iv ++ vKeyDown iv (rtop + 1) rbot).IsChain (KeyAdj k) :=
    isChain_append_of_adj' (.inl (rtop, iv)) (.inl (rtop + 1, iv))
      (hKeyDown_isChain rtop _ iv (by omega) (by omega) (Or.inl le_rfl))
      (vKeyDown_isChain iv _ rbot (by omega) (by omega))
      (hKeyDown_getLast? (by omega)) (vKeyDown_head? _ _ _)
      ⟨by omega, by omega, by omega, by omega, Or.inl ⟨rfl, Or.inl rfl⟩⟩
  exact isChain_append_of_adj' (.inl (rbot, iv)) (.inl (rbot, iv + 1))
    h23 (hKeyUp_isChain rbot _ (3 * k - 1) (by omega) (by omega) (Or.inl le_rfl))
    (by rw [List.getLast?_append_of_ne_nil _ (by simp [vKeyDown])]
        exact vKeyDown_getLast? (by omega))
    (hKeyUp_head? _ _ _)
    ⟨by omega, by omega, by omega, by omega,
      Or.inr ⟨rfl, Or.inl rfl, fun ⟨_, _⟩ ↦ by omega⟩⟩

private lemma handleMidKeys_nodup {k iv : ℕ} (hk : 1 ≤ k) (hi : iv < k) :
    (handleMidKeys k iv).Nodup := by
  let rtop := k + 2 * iv + 1; let rbot := 5 * k - 2 - 2 * iv
  change (hKeyDown rtop (3 * k - 1) iv ++ vKeyDown iv (rtop + 1) rbot ++
    hKeyUp rbot (iv + 1) (3 * k - 1)).Nodup
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨hKeyDown_nodup _ (by omega), vKeyDown_nodup _ _ _, ?_⟩,
    hKeyUp_nodup _ _ _, ?_⟩
  · intro x hx y hy heq
    obtain ⟨c₁, _, _, h1⟩ := mem_hKeyDown (by omega) hx
    obtain ⟨r₂, _, _, h2⟩ := mem_vKeyDown (by omega) hy
    exact gridKey_inl_ne h1 h2 (Or.inl (by omega)) heq
  · intro x hx y hy heq
    obtain ⟨c₂, _, _, h2⟩ := mem_hKeyUp (by omega) hy
    simp only [List.mem_append] at hx
    rcases hx with hx1 | hx2
    · obtain ⟨c₁, _, _, h1⟩ := mem_hKeyDown (by omega) hx1
      exact gridKey_inl_ne h1 h2 (Or.inl (by omega)) heq
    · obtain ⟨r₁, _, _, h1⟩ := mem_vKeyDown (by omega) hx2
      exact gridKey_inl_ne h1 h2 (Or.inr (by omega)) heq

private lemma handleMidKeys_mem {k : ℕ} (hk : 1 ≤ k) (i : Fin k) {x : GridKey}
    (hx : x ∈ handleMidKeys k i.1) :
    (match x with
    | .inl (r, c) => c ≤ 3 * k - 1 ∧ k + 2 * i.1 + 1 ≤ r ∧ r ≤ 5 * k - 2 - 2 * i.1
    | .inr _ => False) ∧ x ∈ inHandleKey k i := by
  have hi := i.isLt
  dsimp only [handleMidKeys, hKeyDown, vKeyDown, hKeyUp] at hx
  simp only [List.mem_append, List.mem_map, List.mem_range] at hx
  rcases hx with (⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩
  · exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega, Or.inl (by omega)⟩
  · exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega,
      Or.inr (Or.inr ⟨rfl, by omega, by omega⟩)⟩
  · exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩

private lemma handleKeys_length {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    2 ≤ (handleKeys k i).length ∧ Even (handleKeys k i).length := by
  have hi := i.isLt
  dsimp only [handleKeys, handleP1, handleMidKeys, handleP5, hKeyDown, vKeyDown, hKeyUp]
  by_cases hev : Even k <;>
    simp only [hev, ↓reduceIte, List.length_append, List.length_cons, List.length_nil,
      List.length_map, List.length_range] <;>
    exact ⟨by omega, ⟨5 * k + 1 - 3 * i.1, by omega⟩⟩

private lemma handleKeys_head? {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    (handleKeys k i).head? =
      some (gridEmbedKey k (⟨k - 1, by omega⟩, ⟨2 * i.1, by have := i.isLt; omega⟩)) := by
  dsimp only [handleKeys, gridEmbedKey]
  rw [List.append_assoc, List.head?_append_of_ne_nil _ (by dsimp [handleP1]; split_ifs <;> simp)]
  dsimp only [handleP1]; split_ifs <;> simp <;> omega

private lemma handleKeys_getLast? {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    (handleKeys k i).getLast? = some (gridEmbedKey k (⟨k - 1, by omega⟩,
      ⟨4 * k - 2 - 2 * i.1, by have := i.isLt; omega⟩)) := by
  dsimp only [handleKeys, gridEmbedKey]
  rw [List.getLast?_append_of_ne_nil _ (by dsimp [handleP5]; split_ifs <;> simp)]
  dsimp only [handleP5]; split_ifs <;> simp <;> have := i.isLt <;> omega

private lemma handleKeys_isChain {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    (handleKeys k i).IsChain (KeyAdj k) := by
  have hi := i.isLt
  let iv := i.1; let rtop := k + 2 * iv + 1; let rbot := 5 * k - 2 - 2 * iv
  have hmhead : (handleMidKeys k iv).head? = some (.inl (rtop, 3 * k - 1)) := by
    dsimp only [handleMidKeys]
    rw [List.append_assoc, List.head?_append_of_ne_nil _ (by simp [hKeyDown]), hKeyDown_head?]
  have hmlast : (handleMidKeys k iv).getLast? = some (.inl (rbot, 3 * k - 1)) := by
    dsimp only [handleMidKeys]
    rw [List.getLast?_append_of_ne_nil _ (by simp [hKeyUp])]; exact hKeyUp_getLast? (by omega)
  dsimp only [handleKeys]
  by_cases hev : Even k <;> rw [Nat.even_iff] at hev
  · have hev' : Even k := Nat.even_iff.mpr hev
    have hc1 : (handleP1 k iv).IsChain (KeyAdj k) := by
      simp only [handleP1, hev', ↓reduceIte, List.isChain_cons_cons,
        List.isChain_singleton, and_true]
      exact ⟨⟨by omega, by omega, by omega, by omega,
          Or.inr ⟨rfl, Or.inr (by omega), fun ⟨_, _⟩ ↦ by omega⟩⟩,
        ⟨by omega, by omega, by omega, by omega, Or.inl ⟨rfl, Or.inl rfl⟩⟩⟩
    have hc1m : (handleP1 k iv ++ handleMidKeys k iv).IsChain (KeyAdj k) :=
      isChain_append_of_adj' (.inl (rtop, 3 * k)) (.inl (rtop, 3 * k - 1)) hc1
        (handleMidKeys_isChain hk hi) (by simp [handleP1, hev', rtop]) hmhead
        ⟨by omega, by omega, by omega, by omega,
          Or.inr ⟨rfl, Or.inr (by omega), fun ⟨he, _⟩ ↦ by rw [Nat.even_iff] at he; omega⟩⟩
    have hc5 : (handleP5 k iv).IsChain (KeyAdj k) := by
      simp only [handleP5, hev', ↓reduceIte, List.isChain_cons_cons,
        List.isChain_singleton, and_true]
      exact ⟨⟨by omega, by omega, Or.inr rfl⟩,
        ⟨by omega, by omega, by omega, by omega, Or.inr ⟨rfl, Or.inl rfl, fun ⟨_, _⟩ ↦ by omega⟩⟩⟩
    exact isChain_append_of_adj' (.inl (rbot, 3 * k - 1)) (.inr (rbot / 2)) hc1m hc5
      (by rw [List.getLast?_append_of_ne_nil _ (by simp [handleMidKeys, hKeyUp])]; exact hmlast)
      (by simp [handleP5, hev', rbot, iv]) ⟨by dsimp [rbot]; omega, by omega, Or.inl rfl⟩
  · have hev' : ¬ Even k := fun h ↦ hev (Nat.even_iff.mp h)
    have hc1 : (handleP1 k iv).IsChain (KeyAdj k) := by
      simp only [handleP1, hev', ↓reduceIte, List.isChain_cons_cons,
        List.isChain_singleton, and_true]
      exact ⟨⟨by omega, by omega, by omega, by omega,
          Or.inr ⟨rfl, Or.inr (by omega), fun ⟨_, _⟩ ↦ by omega⟩⟩,
        ⟨by omega, by omega, by omega, by omega, Or.inl ⟨rfl, Or.inl rfl⟩⟩,
        ⟨by omega, by omega, Or.inr rfl⟩⟩
    have hc1m : (handleP1 k iv ++ handleMidKeys k iv).IsChain (KeyAdj k) :=
      isChain_append_of_adj' (.inr (rtop / 2)) (.inl (rtop, 3 * k - 1)) hc1
        (handleMidKeys_isChain hk hi) (by simp [handleP1, hev', rtop]) hmhead
        ⟨by dsimp [rtop]; omega, by omega, Or.inl rfl⟩
    have hc5 : (handleP5 k iv).IsChain (KeyAdj k) := by
      simp only [handleP5, hev', ↓reduceIte, List.isChain_cons_cons,
        List.isChain_singleton, and_true]
      exact ⟨by omega, by omega, by omega, by omega,
        Or.inr ⟨rfl, Or.inl rfl, fun ⟨_, _⟩ ↦ by omega⟩⟩
    exact isChain_append_of_adj' (.inl (rbot, 3 * k - 1)) (.inl (rbot, 3 * k)) hc1m hc5
      (by rw [List.getLast?_append_of_ne_nil _ (by simp [handleMidKeys, hKeyUp])]; exact hmlast)
      (by simp [handleP5, hev', rbot, iv])
      ⟨by omega, by omega, by omega, by omega,
        Or.inr ⟨rfl, Or.inl (by omega), fun ⟨he, _⟩ ↦ by rw [Nat.even_iff] at he; omega⟩⟩

private lemma handleKeys_nodup {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    (handleKeys k i).Nodup := by
  have hi := i.isLt
  dsimp only [handleKeys]
  rw [List.nodup_append, List.nodup_append]
  have hn1 : (handleP1 k i.1).Nodup := by
    dsimp only [handleP1]
    split_ifs <;>
      simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false,
        List.nodup_nil, and_true, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq,
        not_false_eq_true, true_and] <;>
      omega
  have hn5 : (handleP5 k i.1).Nodup := by
    dsimp only [handleP5]
    split_ifs <;>
      simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false,
        List.nodup_nil, and_true, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq,
        not_false_eq_true, true_and] <;>
      omega
  have hp1_bd : ∀ x ∈ handleP1 k i.1, match x with
      | .inl (r, c) => r ≤ k + 2 * i.1 + 1 ∧ 3 * k ≤ c
      | .inr idx => 2 * idx ≤ k + 2 * i.1 + 1 := by
    intro x hx; dsimp only [handleP1] at hx
    split_ifs at hx <;>
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx <;>
      rcases hx with rfl | rfl | rfl | rfl <;> omega
  have hp5_bd : ∀ x ∈ handleP5 k i.1, match x with
      | .inl (r, c) => r = 5 * k - 2 - 2 * i.1 ∧ 3 * k ≤ c
      | .inr idx => 2 * idx = 5 * k - 2 - 2 * i.1 := by
    intro x hx; dsimp only [handleP5] at hx
    split_ifs at hx with hev <;>
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    · rw [Nat.even_iff] at hev; rcases hx with rfl | rfl | rfl <;> omega
    · rcases hx with rfl | rfl <;> omega
  refine ⟨⟨hn1, handleMidKeys_nodup hk hi, ?_⟩, hn5, ?_⟩
  · intro x hx y hy heq; subst heq
    have h1 := hp1_bd x hx; have hm := (handleMidKeys_mem hk i hy).1
    rcases x with ⟨r, c⟩ | idx <;> omega
  · intro x hx y hy heq; subst heq
    have h5 := hp5_bd x hy
    rcases List.mem_append.mp hx with hx1 | hxm
    · have h1 := hp1_bd x hx1
      rcases x with ⟨r, c⟩ | idx <;> omega
    · have hm := (handleMidKeys_mem hk i hxm).1
      rcases x with ⟨r, c⟩ | idx <;> omega

private lemma handleKeys_mem {k : ℕ} (hk : 1 ≤ k) (i : Fin k) {x : GridKey}
    (hx : x ∈ handleKeys k i) :
    x = gridEmbedKey k (⟨k - 1, by omega⟩, ⟨2 * i.1, by have := i.isLt; omega⟩) ∨
      x = gridEmbedKey k (⟨k - 1, by omega⟩,
        ⟨4 * k - 2 - 2 * i.1, by have := i.isLt; omega⟩) ∨ x ∈ inHandleKey k i := by
  have hi := i.isLt
  dsimp only [handleKeys] at hx
  rcases List.mem_append.mp hx with hx1m | hx5
  · rcases List.mem_append.mp hx1m with hx1 | hxm
    · dsimp only [handleP1] at hx1
      by_cases hev : Even k <;> simp only [hev, ↓reduceIte, List.mem_cons,
          List.mem_nil_iff, or_false] at hx1 <;>
        rcases hx1 with rfl | rfl | rfl | rfl
      · left; simp [gridEmbedKey]; omega
      · right; right; exact ⟨by omega, le_rfl, Or.inl (by omega)⟩
      · right; right; exact ⟨by omega, le_rfl, Or.inl (by omega)⟩
      · left; simp [gridEmbedKey]; omega
      · right; right; exact ⟨by omega, le_rfl, Or.inl (by omega)⟩
      · right; right; exact ⟨by omega, le_rfl, Or.inl (by omega)⟩
      · rw [Nat.even_iff] at hev; right; right; exact ⟨by omega, Or.inl (by omega)⟩
    · exact Or.inr (Or.inr (handleMidKeys_mem hk i hxm).2)
  · dsimp only [handleP5] at hx5
    by_cases hev : Even k <;> simp only [hev, ↓reduceIte, List.mem_cons,
        List.mem_nil_iff, or_false] at hx5 <;>
      rcases hx5 with rfl | rfl | rfl
    · rw [Nat.even_iff] at hev; right; right; exact ⟨by omega, Or.inr (by omega)⟩
    · right; right; exact ⟨by omega, le_rfl, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩
    · right; left; simp [gridEmbedKey]; omega
    · right; right; exact ⟨by omega, le_rfl, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩
    · right; left; simp [gridEmbedKey]; omega

private lemma inHandleKey_bounds {k : ℕ} (i : Fin k) {x : GridKey} (hx : x ∈ inHandleKey k i) :
    inKeyBounds k x := by
  dsimp only [inHandleKey, Set.mem_ofPred_eq] at hx
  rcases x with ⟨_, _⟩ | _ <;> [exact ⟨hx.1, by omega⟩; exact hx.1]

private lemma gridEmbedKey_not_mem_inHandleKey {k : ℕ} (_hk : 1 ≤ k) (i : Fin k)
    (u : Fin k × Fin (4 * k)) : gridEmbedKey k u ∉ inHandleKey k i := by
  dsimp only [gridEmbedKey, inHandleKey, Set.mem_ofPred_eq]
  rintro ⟨_, hle, _⟩; have := u.1.isLt; omega

private lemma inWrapKey_disjoint_inHandleKey {k : ℕ} (r i : Fin k) :
    Disjoint (inWrapKey k r) (inHandleKey k i) := by
  rw [Set.disjoint_left]; rintro (⟨_, _⟩ | _) h1 h2
  · dsimp only [inWrapKey, inShell, Set.mem_ofPred_eq] at h1
    dsimp only [inHandleKey, Set.mem_ofPred_eq] at h2; omega
  · exact False.elim h1

private lemma pairwise_disjoint_inHandleKey {k : ℕ} :
    Pairwise (fun i₁ i₂ : Fin k ↦ Disjoint (inHandleKey k i₁) (inHandleKey k i₂)) := by
  have haux : ∀ a b : Fin k, a.1 < b.1 → Disjoint (inHandleKey k a) (inHandleKey k b) := by
    intro a b hab; have := a.isLt; have := b.isLt; rw [Set.disjoint_left]
    rintro (⟨_, _⟩ | _) h1 h2 <;> dsimp only [inHandleKey, Set.mem_ofPred_eq] at h1 h2 <;> omega
  intro i₁ i₂ hne
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact haux i₁ i₂ hlt
  · exact (haux i₂ i₁ hgt).symm

/-! #### Parity Vortex Chord Paths -/

private def vortexKeys (k : ℕ) (i : Fin k) : List GridKey :=
  let r0 := k + 4 * i.1
  if Even k then
    [.inl (r0, 3 * k + 1), .inl (r0, 3 * k), .inl (r0 + 1, 3 * k), .inl (r0 + 1, 3 * k - 1),
      .inl (r0 + 2, 3 * k - 1), .inr ((r0 + 2) / 2), .inl (r0 + 2, 3 * k),
      .inl (r0 + 2, 3 * k + 1)]
  else
    [.inl (r0, 3 * k + 1), .inl (r0, 3 * k), .inl (r0 + 1, 3 * k), .inr ((r0 + 1) / 2),
      .inl (r0 + 1, 3 * k - 1), .inl (r0 + 2, 3 * k - 1), .inl (r0 + 2, 3 * k),
      .inl (r0 + 2, 3 * k + 1)]

private def inVortexKey (k : ℕ) (i : Fin k) : Set GridKey :=
  { x | match x with
    | .inl (r, c) => r < 2 * (3 * k) ∧ 3 * k - 1 ≤ c ∧ c ≤ 3 * k ∧
        k + 4 * i.1 ≤ r ∧ r ≤ k + 4 * i.1 + 2
    | .inr idx => idx < 3 * k ∧ k + 4 * i.1 ≤ 2 * idx ∧ 2 * idx ≤ k + 4 * i.1 + 2 }

private lemma vortexKeys_length {k : ℕ} (i : Fin k) :
    2 ≤ (vortexKeys k i).length ∧ Even (vortexKeys k i).length := by
  dsimp only [vortexKeys]; split_ifs <;> exact ⟨by simp, ⟨4, by simp⟩⟩

private lemma vortexKeys_head? {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    (vortexKeys k i).head? =
      some (gridEmbedKey k (⟨k - 1, by omega⟩, ⟨4 * i.1, by have := i.isLt; omega⟩)) := by
  dsimp only [vortexKeys, gridEmbedKey]; split_ifs <;> simp <;> omega

private lemma vortexKeys_getLast? {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    (vortexKeys k i).getLast? =
      some (gridEmbedKey k (⟨k - 1, by omega⟩, ⟨4 * i.1 + 2, by have := i.isLt; omega⟩)) := by
  dsimp only [vortexKeys, gridEmbedKey]; split_ifs <;> simp <;> omega

private lemma vortexKeys_isChain {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    (vortexKeys k i).IsChain (KeyAdj k) := by
  have hi := i.isLt
  dsimp only [vortexKeys]
  by_cases hev : Even k <;> simp only [hev, ↓reduceIte, List.isChain_cons_cons,
      List.isChain_singleton, and_true] <;> rw [Nat.even_iff] at hev
  · exact ⟨⟨by omega, by omega, by omega, by omega,
        Or.inr ⟨rfl, Or.inr (by omega), fun ⟨_, _⟩ ↦ by omega⟩⟩,
      ⟨by omega, by omega, by omega, by omega, Or.inl ⟨rfl, Or.inl rfl⟩⟩,
      ⟨by omega, by omega, by omega, by omega,
        Or.inr ⟨rfl, Or.inr (by omega), fun ⟨he, _⟩ ↦ by rw [Nat.even_iff] at he; omega⟩⟩,
      ⟨by omega, by omega, by omega, by omega, Or.inl ⟨rfl, Or.inl rfl⟩⟩,
      ⟨by omega, by omega, Or.inl rfl⟩, ⟨by omega, by omega, Or.inr rfl⟩,
      ⟨by omega, by omega, by omega, by omega, Or.inr ⟨rfl, Or.inl rfl, fun ⟨_, _⟩ ↦ by omega⟩⟩⟩
  · exact ⟨⟨by omega, by omega, by omega, by omega,
        Or.inr ⟨rfl, Or.inr (by omega), fun ⟨_, _⟩ ↦ by omega⟩⟩,
      ⟨by omega, by omega, by omega, by omega, Or.inl ⟨rfl, Or.inl rfl⟩⟩,
      ⟨by omega, by omega, Or.inr rfl⟩, ⟨by omega, by omega, Or.inl rfl⟩,
      ⟨by omega, by omega, by omega, by omega, Or.inl ⟨rfl, Or.inl rfl⟩⟩,
      ⟨by omega, by omega, by omega, by omega,
        Or.inr ⟨rfl, Or.inl (by omega), fun ⟨he, _⟩ ↦ by rw [Nat.even_iff] at he; omega⟩⟩,
      ⟨by omega, by omega, by omega, by omega, Or.inr ⟨rfl, Or.inl rfl, fun ⟨_, _⟩ ↦ by omega⟩⟩⟩

private lemma vortexKeys_nodup {k : ℕ} (hk : 1 ≤ k) (i : Fin k) : (vortexKeys k i).Nodup := by
  dsimp only [vortexKeys]
  split_ifs <;>
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, false_or,
      List.nodup_nil, and_true, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq,
      not_false_eq_true, true_and] <;>
    omega

private lemma vortexKeys_mem {k : ℕ} (hk : 1 ≤ k) (i : Fin k) {x : GridKey}
    (hx : x ∈ vortexKeys k i) :
    x = gridEmbedKey k (⟨k - 1, by omega⟩, ⟨4 * i.1, by have := i.isLt; omega⟩) ∨
      x = gridEmbedKey k (⟨k - 1, by omega⟩, ⟨4 * i.1 + 2, by have := i.isLt; omega⟩) ∨
      x ∈ inVortexKey k i := by
  have hi := i.isLt
  dsimp only [vortexKeys] at hx
  dsimp only [inVortexKey, Set.mem_ofPred_eq]
  by_cases hev : Even k <;> simp only [hev, ↓reduceIte, List.mem_cons,
      List.mem_nil_iff, or_false] at hx <;> rw [Nat.even_iff] at hev <;>
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | (left; simp [gridEmbedKey]; omega) | (right; left; simp [gridEmbedKey]; omega) |
      (right; right; omega)

private lemma inVortexKey_bounds {k : ℕ} (i : Fin k) {x : GridKey} (hx : x ∈ inVortexKey k i) :
    inKeyBounds k x := by
  dsimp only [inVortexKey, Set.mem_ofPred_eq] at hx
  rcases x with ⟨_, _⟩ | _ <;> [exact ⟨hx.1, by omega⟩; exact hx.1]

private lemma gridEmbedKey_not_mem_inVortexKey {k : ℕ} (_hk : 1 ≤ k) (i : Fin k)
    (u : Fin k × Fin (4 * k)) : gridEmbedKey k u ∉ inVortexKey k i := by
  dsimp only [gridEmbedKey, inVortexKey, Set.mem_ofPred_eq]
  rintro ⟨_, _, hle, _⟩; have := u.1.isLt; omega

private lemma inWrapKey_disjoint_inVortexKey {k : ℕ} (r i : Fin k) :
    Disjoint (inWrapKey k r) (inVortexKey k i) := by
  rw [Set.disjoint_left]; rintro (⟨_, _⟩ | _) h1 h2
  · dsimp only [inWrapKey, inShell, Set.mem_ofPred_eq] at h1
    dsimp only [inVortexKey, Set.mem_ofPred_eq] at h2; omega
  · exact False.elim h1

private lemma pairwise_disjoint_inVortexKey {k : ℕ} :
    Pairwise (fun i₁ i₂ : Fin k ↦ Disjoint (inVortexKey k i₁) (inVortexKey k i₂)) := by
  intro i₁ i₂ hne; have hneq : i₁.1 ≠ i₂.1 := Fin.val_ne_of_ne hne
  rw [Set.disjoint_left]; rintro (⟨_, _⟩ | _) h1 h2 <;>
    dsimp only [inVortexKey, Set.mem_ofPred_eq] at h1 h2 <;> omega

/-! #### Main Embedding Theorems -/

private lemma cylindrical_edge_or_wrap {k : ℕ} (hk : 1 ≤ k)
    {u v : Fin k × Fin (4 * k)} (hcyl : (cylindricalGrid k (4 * k)).Adj u v) :
    (universalParityGrid (3 * k)).Adj
      (keyPt k hk (gridEmbedKey k u)) (keyPt k hk (gridEmbedKey k v)) ∨
      ∃ r : Fin k,
        ((r, ⟨4 * k - 1, by omega⟩) = u ∧ (r, ⟨0, by omega⟩) = v) ∨
        ((r, ⟨4 * k - 1, by omega⟩) = v ∧ (r, ⟨0, by omega⟩) = u) := by
  rw [cylindricalGrid_adj] at hcyl
  rcases hcyl with ⟨hp, h2⟩ | ⟨hc, h1⟩
  · exact Or.inl (adj_gridEmbed_radial hk hp h2)
  · rcases u with ⟨r₁, j₁⟩; rcases v with ⟨r₂, j₂⟩; dsimp only at hc h1 ⊢; subst h1
    have : NeZero (4 * k) := ⟨by omega⟩
    have h1val : (1 : Fin (4 * k)).val = 1 := by
      change 1 % (4 * k) = 1; exact Nat.mod_eq_of_lt (by omega)
    have hstep_aux : ∀ {a b : Fin (4 * k)}, b = a + 1 →
        (universalParityGrid (3 * k)).Adj
          (keyPt k hk (gridEmbedKey k (r₁, a))) (keyPt k hk (gridEmbedKey k (r₁, b))) ∨
        ((r₁, ⟨4 * k - 1, by omega⟩) = (r₁, a) ∧ (r₁, ⟨0, by omega⟩) = (r₁, b)) := by
      intro a b hab
      by_cases hj : a.1 + 1 < 4 * k
      · exact Or.inl (adj_gridEmbed_concentric_of_succ hk (by
          have h := congrArg Fin.val hab
          rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hj] at h; exact h.symm))
      · refine Or.inr ⟨Prod.ext rfl (Fin.ext ?_), Prod.ext rfl (Fin.ext ?_)⟩
        · dsimp only; have := a.isLt; omega
        · have h := congrArg Fin.val hab
          have ha : a.1 = 4 * k - 1 := by have := a.isLt; omega
          rw [Fin.val_add, h1val, ha, show 4 * k - 1 + 1 = 4 * k by omega, Nat.mod_self] at h
          exact h.symm
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hc with hv_eq | hu_eq
    · exact (hstep_aux hv_eq).elim Or.inl (fun h ↦ Or.inr ⟨r₁, Or.inl h⟩)
    · exact (hstep_aux hu_eq).elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr ⟨r₁, Or.inr h⟩)

/-- For every $k \ge 1$, the parity handle `Combinatorics.Grid.parityHandle` $k$ is an odd minor
of `Combinatorics.Grid.universalParityGrid` $(3k)$. -/
theorem isOddMinor_parityHandle_universalParityGrid {k : ℕ} (hk : 1 ≤ k) :
    SimpleGraph.IsOddMinor (parityHandle k) (universalParityGrid (3 * k)) := by
  let src : Fin k ⊕ Fin k → Fin k × Fin (4 * k) :=
    Sum.elim (fun r ↦ (r, ⟨4 * k - 1, by omega⟩))
      (fun i ↦ (⟨k - 1, by omega⟩, ⟨2 * i.1, by have := i.isLt; omega⟩))
  let dst : Fin k ⊕ Fin k → Fin k × Fin (4 * k) :=
    Sum.elim (fun r ↦ (r, ⟨0, by omega⟩))
      (fun i ↦ (⟨k - 1, by omega⟩, ⟨4 * k - 2 - 2 * i.1, by have := i.isLt; omega⟩))
  refine odd_key_model_to_odd_minor hk (gridEmbedKey k) (gridEmbedKey_bounds k)
    (gridEmbedKey_injective k) src dst
    (Sum.elim (wrapKeys k) (handleKeys k)) (Sum.elim (inWrapKey k) (inHandleKey k))
    (Sum.rec (wrapKeys_length hk) (handleKeys_length hk))
    (Sum.rec (wrapKeys_head? hk) (handleKeys_head? hk))
    (Sum.rec (wrapKeys_getLast? hk) (handleKeys_getLast? hk))
    (Sum.rec (wrapKeys_isChain hk) (handleKeys_isChain hk))
    (Sum.rec (wrapKeys_nodup hk) (handleKeys_nodup hk))
    (Sum.rec (fun r _ hx ↦ wrapKeys_mem hk r hx) (fun i _ hx ↦ handleKeys_mem hk i hx))
    (Sum.rec (fun r _ hx ↦ inWrapKey_bounds r hx) (fun i _ hx ↦ inHandleKey_bounds i hx))
    (Sum.rec (gridEmbedKey_not_mem_inWrapKey hk) (gridEmbedKey_not_mem_inHandleKey hk)) ?_ ?_
  · rintro (r₁ | i₁) (r₂ | i₂) hne
    · exact pairwise_disjoint_inWrapKey (fun h ↦ hne (congrArg Sum.inl h))
    · exact inWrapKey_disjoint_inHandleKey r₁ i₂
    · exact (inWrapKey_disjoint_inHandleKey r₂ i₁).symm
    · exact pairwise_disjoint_inHandleKey (fun h ↦ hne (congrArg Sum.inr h))
  · intro u v hadj
    rw [parityHandle_adj] at hadj
    rcases hadj with hcyl | ⟨hu1, hv1, i, hch⟩
    · rcases cylindrical_edge_or_wrap hk hcyl with hdir | ⟨r, hr | hr⟩ <;>
        [exact Or.inl hdir; exact Or.inr ⟨.inl r, Or.inl hr⟩; exact Or.inr ⟨.inl r, Or.inr hr⟩]
    · refine Or.inr ⟨.inr i, ?_⟩
      rcases hch with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
      · left; refine ⟨Prod.ext (Fin.ext ?_) (Fin.ext ?_), Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩ <;>
          simp [src, dst, hu1, hv1, hu2, hv2]
      · right; refine ⟨Prod.ext (Fin.ext ?_) (Fin.ext ?_), Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩ <;>
          simp [src, dst, hu1, hv1, hu2, hv2]

/-- **Main embedding theorem for parity vortices**: for every $k \ge 1$, the parity vortex
`Combinatorics.Grid.parityVortex` $k$ is an odd minor of
`Combinatorics.Grid.universalParityGrid` $(3k)$. -/
theorem isOddMinor_parityVortex_universalParityGrid {k : ℕ} (hk : 1 ≤ k) :
    SimpleGraph.IsOddMinor (parityVortex k) (universalParityGrid (3 * k)) := by
  let src : Fin k ⊕ Fin k → Fin k × Fin (4 * k) :=
    Sum.elim (fun r ↦ (r, ⟨4 * k - 1, by omega⟩))
      (fun i ↦ (⟨k - 1, by omega⟩, ⟨4 * i.1, by have := i.isLt; omega⟩))
  let dst : Fin k ⊕ Fin k → Fin k × Fin (4 * k) :=
    Sum.elim (fun r ↦ (r, ⟨0, by omega⟩))
      (fun i ↦ (⟨k - 1, by omega⟩, ⟨4 * i.1 + 2, by have := i.isLt; omega⟩))
  refine odd_key_model_to_odd_minor hk (gridEmbedKey k) (gridEmbedKey_bounds k)
    (gridEmbedKey_injective k) src dst
    (Sum.elim (wrapKeys k) (vortexKeys k)) (Sum.elim (inWrapKey k) (inVortexKey k))
    (Sum.rec (wrapKeys_length hk) (fun i ↦ vortexKeys_length i))
    (Sum.rec (wrapKeys_head? hk) (vortexKeys_head? hk))
    (Sum.rec (wrapKeys_getLast? hk) (vortexKeys_getLast? hk))
    (Sum.rec (wrapKeys_isChain hk) (vortexKeys_isChain hk))
    (Sum.rec (wrapKeys_nodup hk) (vortexKeys_nodup hk))
    (Sum.rec (fun r _ hx ↦ wrapKeys_mem hk r hx) (fun i _ hx ↦ vortexKeys_mem hk i hx))
    (Sum.rec (fun r _ hx ↦ inWrapKey_bounds r hx) (fun i _ hx ↦ inVortexKey_bounds i hx))
    (Sum.rec (gridEmbedKey_not_mem_inWrapKey hk) (gridEmbedKey_not_mem_inVortexKey hk)) ?_ ?_
  · rintro (r₁ | i₁) (r₂ | i₂) hne
    · exact pairwise_disjoint_inWrapKey (fun h ↦ hne (congrArg Sum.inl h))
    · exact inWrapKey_disjoint_inVortexKey r₁ i₂
    · exact (inWrapKey_disjoint_inVortexKey r₂ i₁).symm
    · exact pairwise_disjoint_inVortexKey (fun h ↦ hne (congrArg Sum.inr h))
  · intro u v hadj
    rw [parityVortex_adj] at hadj
    rcases hadj with hcyl | ⟨hu1, hv1, i, hch⟩
    · rcases cylindrical_edge_or_wrap hk hcyl with hdir | ⟨r, hr | hr⟩ <;>
        [exact Or.inl hdir; exact Or.inr ⟨.inl r, Or.inl hr⟩; exact Or.inr ⟨.inl r, Or.inr hr⟩]
    · refine Or.inr ⟨.inr i, ?_⟩
      rcases hch with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
      · left; refine ⟨Prod.ext (Fin.ext ?_) (Fin.ext ?_), Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩ <;>
          simp [src, dst, hu1, hv1, hu2, hv2]
      · right; refine ⟨Prod.ext (Fin.ext ?_) (Fin.ext ?_), Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩ <;>
          simp [src, dst, hu1, hv1, hu2, hv2]

/-- Concrete witness at order $k = 1$: `Combinatorics.Grid.parityHandle` $1$ is an odd minor of
`Combinatorics.Grid.universalParityGrid` $3$. -/
theorem isOddMinor_parityHandle_universalParityGrid_one :
    SimpleGraph.IsOddMinor (parityHandle 1) (universalParityGrid 3) :=
  isOddMinor_parityHandle_universalParityGrid le_rfl

/-- Concrete witness at order $k = 1$: `Combinatorics.Grid.parityVortex` $1$ is an odd minor of
`Combinatorics.Grid.universalParityGrid` $3$. -/
theorem isOddMinor_parityVortex_universalParityGrid_one :
    SimpleGraph.IsOddMinor (parityVortex 1) (universalParityGrid 3) :=
  isOddMinor_parityVortex_universalParityGrid le_rfl

end OddMinorEmbeddings

end Combinatorics.Grid
