module

public import PaperLib.Combinatorics.Ramsey.GowersBlock

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Algebra.Semigroup
import Mathlib.Topology.Compactification.StoneCech

/-!
# Gowers' $\mathrm{FIN}_k$ Ramsey Theorem

This module proves Gowers' $\mathrm{FIN}_k$ Ramsey theorem directly under standard Lean axioms
using cofinal ultrafilters on subblocks equipped with the pointwise-maximum semigroup operation
(Gowers 1992; Todorčević 2010), together with its finite-coloring and ideal-partition corollaries
and sharpness counterexamples.

1. **Absorbing cofinal idempotents**: On `Ultrafilter (SubBlock k)`, the convolution
   `ufMul u v := u.bind (fun p ↦ v.map (p ⊔ ·))` is associative and continuous in its first
   argument. Using Ellis--Numakura (`exists_idempotent_in_compact_subsemigroup`), we inductively
   construct cofinal ultrafilters `u 1, ..., u k` concentrating on subblocks of `maxVal = j` such
   that `ufMul (u i) (u j) = u (max i j)` and `(u k).map (tetris^[i]) = u (k - i)`.
2. **Gowers' $\mathrm{FIN}_k$ Ramsey theorem (`Combinatorics.exists_subseq_span_subset_or_compl`)**:
   Every partition of `FinBlock k` admits a subsequence `Q ≤ P` with `Q.span ⊆ X` or
   `Q.span ⊆ Xᶜ`, proved for `FinBlock k` from the cofinal idempotent tower and relativized to
   arbitrary `P : BlockSeq k` via `BlockSeq.pullbackSeq`.
3. **Corollaries and sharpness**: Finite-coloring Ramsey theorem
   (`Combinatorics.exists_subseq_span_monochromatic`), ideal-partition form
   (`Combinatorics.exists_subseq_span_subset_mem_of_span_subset_union`), Hindman base case
   `k = 1` (`Combinatorics.exists_subseq_span_subset_or_compl_one`), finiteness of finite-sequence
   spans (`Combinatorics.FinBlockSeq.span_finite`), and sharpness against finite sequences and
   infinite `ℕ`-colorings.

## Main declarations

- `Combinatorics.exists_subseq_span_subset_or_compl`
- `Combinatorics.exists_subseq_span_subset_mem_of_span_subset_union`
- `Combinatorics.exists_subseq_span_monochromatic`
- `Combinatorics.exists_subseq_span_subset_or_compl_one`
- `Combinatorics.FinBlockSeq.span_finite`
- `Combinatorics.exists_not_finBlockSeq_span_monochromatic`
- `Combinatorics.exists_natColoring_no_monochromatic_subseq`
-/

public section

namespace Combinatorics

section UltrafilterSemigroup

private noncomputable def ufMul {k : ℕ} (u v : Ultrafilter (SubBlock k)) :
    Ultrafilter (SubBlock k) :=
  u.bind (fun p ↦ v.map (p ⊔ ·))

private lemma mem_ufMul_iff {k : ℕ} {u v : Ultrafilter (SubBlock k)} {A : Set (SubBlock k)} :
    A ∈ ufMul u v ↔ {p : SubBlock k | {q : SubBlock k | p ⊔ q ∈ A} ∈ v} ∈ u :=
  Iff.rfl

private lemma ufMul_assoc {k : ℕ} (u v w : Ultrafilter (SubBlock k)) :
    ufMul (ufMul u v) w = ufMul u (ufMul v w) := by
  ext A
  simp only [mem_ufMul_iff, Set.mem_ofPred_eq, SubBlock.max_assoc]

private lemma continuous_ufMul_left {k : ℕ} (v : Ultrafilter (SubBlock k)) :
    Continuous (fun u : Ultrafilter (SubBlock k) ↦ ufMul u v) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨A, rfl⟩
  exact ultrafilter_isOpen_basic {p : SubBlock k | {q : SubBlock k | p ⊔ q ∈ A} ∈ v}

private lemma continuous_ultrafilter_map {α β : Type*} (f : α → β) :
    Continuous (Ultrafilter.map f) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨A, rfl⟩
  exact ultrafilter_isOpen_basic (f ⁻¹' A)

private def cofinalSet (k N : ℕ) : Set (SubBlock k) :=
  {s : SubBlock k | ∀ a ∈ s.support, N ≤ a}

private def levelSet (k j : ℕ) : Set (SubBlock k) :=
  {s : SubBlock k | s.maxVal = j}

private def cofinalLayer (k j : ℕ) : Set (Ultrafilter (SubBlock k)) :=
  {u | levelSet k j ∈ u ∧ ∀ N : ℕ, cofinalSet k N ∈ u}

private lemma isClosed_cofinalLayer (k j : ℕ) : IsClosed (cofinalLayer k j) := by
  have heq : cofinalLayer k j =
      {u : Ultrafilter (SubBlock k) | levelSet k j ∈ u} ∩
        ⋂ N : ℕ, {u : Ultrafilter (SubBlock k) | cofinalSet k N ∈ u} := by
    ext u; simp [cofinalLayer]
  rw [heq]
  exact (ultrafilter_isClosed_basic _).inter (isClosed_iInter fun _ ↦ ultrafilter_isClosed_basic _)

private lemma cofinalLayer_nonempty {k j : ℕ} (hjk : j ≤ k) :
    (cofinalLayer k j).Nonempty := by
  classical
  let S : Set (Set (SubBlock k)) := {levelSet k j} ∪ Set.range (cofinalSet k)
  have hcond : ∀ T : Finset (Set (SubBlock k)), (↑T : Set (Set (SubBlock k))) ⊆ S →
      (⋂₀ (↑T : Set (Set (SubBlock k)))).Nonempty := by
    intro T hT
    have hM_exists : ∃ M : ℕ, ∀ A ∈ T,
        ∀ s : SubBlock k, s.maxVal = j → (∀ a ∈ s.support, M ≤ a) → s ∈ A := by
      induction T using Finset.induction_on with
      | empty => exact ⟨0, fun _ hA ↦ False.elim (Finset.notMem_empty _ hA)⟩
      | @insert A T hAT ih =>
        have hT' : (↑T : Set (Set (SubBlock k))) ⊆ S :=
          fun B hB ↦ hT (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hB))
        obtain ⟨M₀, hM₀⟩ := ih hT'
        have hAS : A ∈ S := hT (Finset.mem_coe.mpr (Finset.mem_insert_self A T))
        rcases hAS with rfl | ⟨N, rfl⟩
        · refine ⟨M₀, fun B hB s hs_max hs_cof ↦ ?_⟩
          rcases Finset.mem_insert.mp hB with rfl | hBT
          · exact hs_max
          · exact hM₀ B hBT s hs_max hs_cof
        · refine ⟨max M₀ N, fun B hB s hs_max hs_cof ↦ ?_⟩
          rcases Finset.mem_insert.mp hB with rfl | hBT
          · exact fun a ha ↦ le_trans (le_max_right M₀ N) (hs_cof a ha)
          · exact hM₀ B hBT s hs_max (fun a ha ↦ le_trans (le_max_left M₀ N) (hs_cof a ha))
    obtain ⟨M, hM⟩ := hM_exists
    let s : SubBlock k := ⟨Finsupp.single M j, fun m ↦ by
      by_cases hm : m = M <;> simp [hm, hjk, Finsupp.single_eq_of_ne]⟩
    have hs_max : s.maxVal = j := by
      refine le_antisymm ?_ ?_
      · rw [SubBlock.maxVal_def]
        refine Finset.sup_le fun m _ ↦ ?_
        change Finsupp.single M j m ≤ j
        by_cases hm : m = M <;> simp [hm]
      · calc j = s M := by change j = Finsupp.single M j M; simp
          _ ≤ s.maxVal := s.apply_le_maxVal M
    have hs_cof : ∀ a ∈ s.support, M ≤ a := by
      intro a ha
      rw [SubBlock.mem_support_iff] at ha
      change Finsupp.single M j a ≠ 0 at ha
      by_cases haM : a = M
      · subst haM; exact le_rfl
      · simp [haM] at ha
    exact ⟨s, Set.mem_sInter.mpr fun A hAT ↦ hM A (Finset.mem_coe.mp hAT) s hs_max hs_cof⟩
  obtain ⟨u, hu⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty S hcond
  exact ⟨u, hu (Set.mem_union_left _ rfl), fun N ↦ hu (Set.mem_union_right _ ⟨N, rfl⟩)⟩

private lemma ufMul_mem_cofinalLayer {k i j : ℕ} {u v : Ultrafilter (SubBlock k)}
    (hu : u ∈ cofinalLayer k i) (hv : v ∈ cofinalLayer k j) :
    ufMul u v ∈ cofinalLayer k (max i j) := by
  refine ⟨?_, fun N ↦ ?_⟩
  · rw [mem_ufMul_iff]
    refine Filter.mem_of_superset hu.1 fun p hp ↦ ?_
    refine Filter.mem_of_superset hv.1 fun q hq ↦ ?_
    change (p ⊔ q).maxVal = max i j
    rw [SubBlock.maxVal_max, hp, hq]
  · rw [mem_ufMul_iff]
    refine Filter.mem_of_superset (hu.2 N) fun p hp ↦ ?_
    refine Filter.mem_of_superset (hv.2 N) fun q hq ↦ ?_
    intro a ha
    rw [SubBlock.support_max, Finset.mem_union] at ha
    exact ha.elim (hp a) (hq a)

private lemma map_tetris_ufMul {k : ℕ} (u v : Ultrafilter (SubBlock k)) :
    (ufMul u v).map SubBlock.tetris =
      ufMul (u.map SubBlock.tetris) (v.map SubBlock.tetris) := by
  ext A
  simp only [Ultrafilter.mem_map, mem_ufMul_iff, Set.mem_preimage, SubBlock.tetris_max]
  rfl

private lemma map_tetris_ufMul_of_one {k : ℕ} {u v : Ultrafilter (SubBlock k)}
    (hu : u ∈ cofinalLayer k 1) :
    (ufMul u v).map SubBlock.tetris = v.map SubBlock.tetris := by
  ext A
  simp only [Ultrafilter.mem_map, mem_ufMul_iff]
  constructor
  · intro h
    obtain ⟨p, hp1, hpv⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hu.1 h)
    have hpt0 : p.tetris = 0 :=
      SubBlock.maxVal_eq_zero_iff.mp (by simp [show p.maxVal = 1 from hp1])
    refine Filter.mem_of_superset hpv fun q hq ↦ ?_
    change q.tetris ∈ A
    simpa [SubBlock.tetris_max, hpt0] using hq
  · intro hvA
    refine Filter.mem_of_superset hu.1 fun p hp1 ↦ ?_
    have hpt0 : p.tetris = 0 :=
      SubBlock.maxVal_eq_zero_iff.mp (by simp [show p.maxVal = 1 from hp1])
    refine Filter.mem_of_superset hvA fun q hq ↦ ?_
    change (p ⊔ q).tetris ∈ A
    simpa [SubBlock.tetris_max, hpt0] using hq

private noncomputable def liftSub (k : ℕ) (p : SubBlock k) : SubBlock k :=
  ⟨p.toFinsupp.mapRange (fun v ↦ if v = 0 then 0 else if v < k then v + 1 else k) (by simp),
    fun n ↦ by
      change (if p n = 0 then 0 else if p n < k then p n + 1 else k) ≤ k
      split_ifs <;> omega⟩

private lemma exists_cofinal_lift {k j : ℕ} (hj : 0 < j) (hjk : j < k)
    {u : Ultrafilter (SubBlock k)} (hu : u ∈ cofinalLayer k j) :
    ∃ w ∈ cofinalLayer k (j + 1), w.map SubBlock.tetris = u := by
  refine ⟨u.map (liftSub k), ⟨?_, fun N ↦ ?_⟩, ?_⟩
  · rw [Ultrafilter.mem_map]
    refine Filter.mem_of_superset hu.1 fun p hp ↦ ?_
    change (liftSub k p).maxVal = j + 1
    have hp_val : p.maxVal = j := hp
    have hp_pos : p ≠ 0 := SubBlock.maxVal_pos_iff.mp (hp_val ▸ hj)
    refine le_antisymm ?_ ?_
    · rw [SubBlock.maxVal_def]
      refine Finset.sup_le fun n _ ↦ ?_
      change (if p n = 0 then 0 else if p n < k then p n + 1 else k) ≤ j + 1
      have hle : p n ≤ j := hp_val ▸ p.apply_le_maxVal n
      split_ifs <;> omega
    · obtain ⟨n₀, hn₀⟩ := p.exists_apply_eq_maxVal hp_pos
      have hn₀j : p n₀ = j := hn₀.trans hp_val
      have hlift_n₀ : liftSub k p n₀ = j + 1 := by
        change (if p n₀ = 0 then 0 else if p n₀ < k then p n₀ + 1 else k) = j + 1
        split_ifs with h0 hlt
        · exact False.elim (Nat.ne_of_gt hj (hn₀j ▸ h0))
        · rw [hn₀j]
        · exact False.elim (hlt (hn₀j ▸ hjk))
      exact hlift_n₀ ▸ (liftSub k p).apply_le_maxVal n₀
  · rw [Ultrafilter.mem_map]
    refine Filter.mem_of_superset (hu.2 N) fun p hp a ha ↦ ?_
    rw [SubBlock.mem_support_iff] at ha
    have ha_p : a ∈ p.support := by
      rw [SubBlock.mem_support_iff]
      intro h0
      apply ha
      change (if p a = 0 then 0 else if p a < k then p a + 1 else k) = 0
      simp [h0]
    exact hp a ha_p
  · ext A
    rw [Ultrafilter.mem_map, Ultrafilter.mem_map]
    have hsub : {p : SubBlock k | (liftSub k p).tetris = p} ∈ u := by
      refine Filter.mem_of_superset hu.1 fun p hp ↦ ?_
      have hp_val : p.maxVal = j := hp
      ext n
      rw [SubBlock.tetris_apply]
      change (if p n = 0 then 0 else if p n < k then p n + 1 else k) - 1 = p n
      have hle : p n ≤ j := hp_val ▸ p.apply_le_maxVal n
      split_ifs <;> omega
    constructor
    · intro h
      refine Filter.mem_of_superset (Filter.inter_mem hsub h) fun p ⟨heq, hpA⟩ ↦ ?_
      change (liftSub k p).tetris ∈ A at hpA
      rwa [← heq]
    · intro h
      refine Filter.mem_of_superset (Filter.inter_mem hsub h) fun p ⟨heq, hpA⟩ ↦ ?_
      change (liftSub k p).tetris ∈ A
      rwa [heq]

private lemma exists_absorbing_cofinal_idempotents (k : ℕ) :
    ∀ m, 1 ≤ m → m ≤ k →
      ∃ u : ℕ → Ultrafilter (SubBlock k),
        (∀ j, 1 ≤ j → j ≤ m → u j ∈ cofinalLayer k j) ∧
        (∀ i j, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ m → ufMul (u i) (u j) = u (max i j)) ∧
        (∀ j, 2 ≤ j → j ≤ m → (u j).map SubBlock.tetris = u (j - 1)) := by
  intro m hm1 hmk
  let : Semigroup (Ultrafilter (SubBlock k)) :=
    { mul := ufMul, mul_assoc := ufMul_assoc }
  have hcont : ∀ r : Ultrafilter (SubBlock k), Continuous (· * r) := continuous_ufMul_left
  induction m with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hm1)
  | succ m ih =>
    rcases m with _ | m
    · obtain ⟨u₁, hu₁_layer, hu₁_idem⟩ := exists_idempotent_in_compact_subsemigroup hcont
        (cofinalLayer k 1) (cofinalLayer_nonempty hmk)
        (isClosed_cofinalLayer k 1).isCompact
        (fun x hx y hy ↦ by
          change ufMul x y ∈ cofinalLayer k 1
          simpa only [Nat.max_self] using ufMul_mem_cofinalLayer hx hy)
      refine ⟨fun _ ↦ u₁, fun j hj1 hjm ↦ by
          have : j = 1 := by omega
          subst this; exact hu₁_layer,
        fun i j hi1 him hj1 hjm ↦ by
          have hi : i = 1 := by omega
          have hj : j = 1 := by omega
          subst hi hj; exact hu₁_idem,
        fun j hj2 hjm ↦ False.elim (by omega)⟩
    · let m' := m + 1
      have hm'1 : 1 ≤ m' := Nat.succ_pos m
      have hm'k : m' ≤ k := le_trans (Nat.le_succ m') hmk
      obtain ⟨u_prev, hu_layer, hu_mul, hu_tet⟩ := ih hm'1 hm'k
      let L : Set (Ultrafilter (SubBlock k)) :=
        {w ∈ cofinalLayer k (m' + 1) |
          w.map SubBlock.tetris = u_prev m' ∧ ufMul w (u_prev m') = w}
      have hL_closed : IsClosed L := by
        have h1 : IsClosed (cofinalLayer k (m' + 1)) := isClosed_cofinalLayer k (m' + 1)
        have h2 : IsClosed {w : Ultrafilter (SubBlock k) | w.map SubBlock.tetris = u_prev m'} :=
          isClosed_eq (continuous_ultrafilter_map SubBlock.tetris) continuous_const
        have h3 : IsClosed {w : Ultrafilter (SubBlock k) | ufMul w (u_prev m') = w} :=
          isClosed_eq (continuous_ufMul_left (u_prev m')) continuous_id
        exact h1.inter (h2.inter h3)
      obtain ⟨w₀, hw₀_layer, hw₀_tet⟩ :=
        exists_cofinal_lift hm'1 hmk (hu_layer m' hm'1 le_rfl)
      have hmul_tet : ∀ w ∈ cofinalLayer k (m' + 1),
          w.map SubBlock.tetris = u_prev m' →
          (ufMul w (u_prev m')).map SubBlock.tetris = u_prev m' := by
        intro w _ hwt
        rw [map_tetris_ufMul, hwt]
        rcases eq_or_lt_of_le hm'1 with hm1 | hm2
        · rw [← hm1]
          have h1 : (u_prev 1).map SubBlock.tetris = pure 0 := by
            ext A
            rw [Ultrafilter.mem_map, Ultrafilter.mem_pure]
            have h0 : {p : SubBlock k | p.tetris = 0} ∈ u_prev 1 := by
              refine Filter.mem_of_superset (hu_layer 1 le_rfl hm'1).1 fun p hp ↦ ?_
              exact SubBlock.maxVal_eq_zero_iff.mp (by simp [show p.maxVal = 1 from hp])
            constructor
            · intro h
              obtain ⟨p, hpt, hpA⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem h0 h)
              change p.tetris ∈ A at hpA
              rwa [hpt] at hpA
            · intro h0A
              refine Filter.mem_of_superset h0 fun p hp0 ↦ ?_
              change p.tetris ∈ A
              rwa [hp0]
          have heq_zero : ∀ z : Ultrafilter (SubBlock k), ufMul z (pure 0) = z := fun z ↦ by
            ext A; simp [mem_ufMul_iff]
          rw [h1, heq_zero]
        · rw [hu_tet m' hm2 le_rfl, hu_mul m' (m' - 1) hm'1 le_rfl (by omega) (by omega)]
          congr 1; omega
      have hL_ne : L.Nonempty := by
        refine ⟨ufMul w₀ (u_prev m'), ?_, hmul_tet w₀ hw₀_layer hw₀_tet, ?_⟩
        · have heq : max (m' + 1) m' = m' + 1 := Nat.max_eq_left (Nat.le_succ m')
          exact heq ▸ ufMul_mem_cofinalLayer hw₀_layer (hu_layer m' hm'1 le_rfl)
        · rw [ufMul_assoc, hu_mul m' m' hm'1 le_rfl hm'1 le_rfl, Nat.max_self]
      have hL_mul : ∀ x ∈ L, ∀ y ∈ L, ufMul x y ∈ L := by
        rintro x ⟨hx_layer, hx_tet, _⟩ y ⟨hy_layer, hy_tet, hy_mul⟩
        refine ⟨?_, ?_, ?_⟩
        · have heq : max (m' + 1) (m' + 1) = m' + 1 := Nat.max_self _
          exact heq ▸ ufMul_mem_cofinalLayer hx_layer hy_layer
        · rw [map_tetris_ufMul, hx_tet, hy_tet,
            hu_mul m' m' hm'1 le_rfl hm'1 le_rfl, Nat.max_self]
        · rw [ufMul_assoc, hy_mul]
      obtain ⟨w, ⟨hw_layer, hw_tet, hw_abs⟩, hw_idem⟩ :=
        exists_idempotent_in_compact_subsemigroup hcont L hL_ne hL_closed.isCompact
          (fun x hx y hy ↦ hL_mul x hx y hy)
      change ufMul w w = w at hw_idem
      let u_top := ufMul (u_prev m') w
      have hu_top_layer : u_top ∈ cofinalLayer k (m' + 1) := by
        have heq : max m' (m' + 1) = m' + 1 := Nat.max_eq_right (Nat.le_succ m')
        exact heq ▸ ufMul_mem_cofinalLayer (hu_layer m' hm'1 le_rfl) hw_layer
      have hu_top_idem : ufMul u_top u_top = u_top := by
        dsimp only [u_top]
        calc ufMul (ufMul (u_prev m') w) (ufMul (u_prev m') w)
            = ufMul (u_prev m') (ufMul (ufMul w (u_prev m')) w) := by simp only [ufMul_assoc]
          _ = ufMul (u_prev m') (ufMul w w) := by rw [hw_abs]
          _ = ufMul (u_prev m') w := by rw [hw_idem]
      have hu_top_left : ufMul (u_prev m') u_top = u_top := by
        dsimp only [u_top]
        rw [← ufMul_assoc, hu_mul m' m' hm'1 le_rfl hm'1 le_rfl, Nat.max_self]
      have hu_top_right : ufMul u_top (u_prev m') = u_top := by
        dsimp only [u_top]
        rw [ufMul_assoc, hw_abs]
      have hu_top_tet : u_top.map SubBlock.tetris = u_prev m' := by
        dsimp only [u_top]
        rcases eq_or_lt_of_le hm'1 with hm1 | hm2
        · rw [← hm1] at hw_tet ⊢
          rw [map_tetris_ufMul_of_one (hu_layer 1 le_rfl hm'1)]
          exact hw_tet
        · rw [map_tetris_ufMul, hu_tet m' hm2 le_rfl, hw_tet,
            hu_mul (m' - 1) m' (by omega) (by omega) hm'1 le_rfl]
          congr 1; omega
      let u : ℕ → Ultrafilter (SubBlock k) := fun j ↦ if j = m' + 1 then u_top else u_prev j
      refine ⟨u, ?_, ?_, ?_⟩
      · intro j hj1 hjm
        dsimp only [u]
        split_ifs with hj
        · exact hj ▸ hu_top_layer
        · exact hu_layer j hj1 (by omega)
      · intro i j hi1 him hj1 hjm
        dsimp only [u]
        by_cases hi : i = m' + 1 <;> by_cases hj : j = m' + 1
        · subst hi hj; simp [hu_top_idem]
        · subst hi
          have hjm' : j ≤ m' := by omega
          have hmax : max (m' + 1) j = m' + 1 := Nat.max_eq_left hjm
          simp only [↓reduceIte, hj, hmax]
          calc ufMul u_top (u_prev j)
              = ufMul (ufMul u_top (u_prev m')) (u_prev j) := by rw [hu_top_right]
            _ = ufMul u_top (ufMul (u_prev m') (u_prev j)) := ufMul_assoc _ _ _
            _ = ufMul u_top (u_prev m') := by
              rw [hu_mul m' j hm'1 le_rfl hj1 hjm', Nat.max_eq_left hjm']
            _ = u_top := hu_top_right
        · subst hj
          have him' : i ≤ m' := by omega
          have hmax : max i (m' + 1) = m' + 1 := Nat.max_eq_right him
          simp only [hi, ↓reduceIte, hmax]
          calc ufMul (u_prev i) u_top
              = ufMul (u_prev i) (ufMul (u_prev m') u_top) := by rw [hu_top_left]
            _ = ufMul (ufMul (u_prev i) (u_prev m')) u_top := (ufMul_assoc _ _ _).symm
            _ = ufMul (u_prev m') u_top := by
              rw [hu_mul i m' hi1 him' hm'1 le_rfl, Nat.max_eq_right him']
            _ = u_top := hu_top_left
        · have him' : i ≤ m' := by omega
          have hjm' : j ≤ m' := by omega
          have hne_max : max i j ≠ m' + 1 := by omega
          simp only [hi, hj, hne_max, ↓reduceIte]
          exact hu_mul i j hi1 him' hj1 hjm'
      · intro j hj2 hjm
        dsimp only [u]
        by_cases hj : j = m' + 1
        · subst hj
          simp [hu_top_tet]
        · have hjm' : j ≤ m' := by omega
          have hsub : j - 1 ≠ m' + 1 := by omega
          simp [hj, hsub, hu_tet j hj2 hjm']

private lemma exists_tower_subblock {k : ℕ} (hk : 0 < k) :
    ∃ u : ℕ → Ultrafilter (SubBlock k),
      (∀ j, 1 ≤ j → j ≤ k → u j ∈ cofinalLayer k j) ∧
      (∀ i j, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k → ufMul (u i) (u j) = u (max i j)) ∧
      (∀ i < k, (u k).map (SubBlock.tetris^[i]) = u (k - i)) := by
  obtain ⟨u, hlayer, hmul, htet⟩ := exists_absorbing_cofinal_idempotents k k hk le_rfl
  refine ⟨u, hlayer, hmul, fun i hi ↦ ?_⟩
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ', ← Ultrafilter.map_map, ih (Nat.lt_of_succ_lt hi),
      htet (k - i) (by omega) (Nat.sub_le k i)]
    congr 1

end UltrafilterSemigroup

section RamseyProof

private def GoodSubBlock (k : ℕ) (Y : Set (SubBlock k)) (u : ℕ → Ultrafilter (SubBlock k))
    (s : SubBlock k) : Prop :=
  if s.maxVal = k then
    s ∈ Y ∧ ∀ r ∈ Finset.Icc 1 k, {q : SubBlock k | s ⊔ q ∈ Y} ∈ u r
  else
    {q : SubBlock k | s ⊔ q ∈ Y} ∈ u k

private structure StepState (k : ℕ) (Y : Set (SubBlock k))
    (u : ℕ → Ultrafilter (SubBlock k)) where
  H : Finset (SubBlock k)
  bound : ℕ
  hH_good : ∀ s ∈ H, s.maxVal ≤ k ∧ GoodSubBlock k Y u s
  hH_bound : ∀ s ∈ H, ∀ a ∈ s.support, a < bound
  hH_zero : (0 : SubBlock k) ∈ H

private lemma exists_nextBlock_from_state {k : ℕ} (hk : 0 < k) (Y : Set (SubBlock k))
    (u : ℕ → Ultrafilter (SubBlock k))
    (hlayer : ∀ j, 1 ≤ j → j ≤ k → u j ∈ cofinalLayer k j)
    (hmul : ∀ i j, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k → ufMul (u i) (u j) = u (max i j))
    (htet : ∀ i < k, (u k).map (SubBlock.tetris^[i]) = u (k - i))
    (st : StepState k Y u) :
    ∃ p : FinBlock k,
      (∀ a ∈ p.support, st.bound ≤ a) ∧
      (∀ s ∈ st.H, ∀ i ≤ k, GoodSubBlock k Y u (s ⊔ SubBlock.tetris^[i] p.toSubBlock)) := by
  classical
  have hgood_pair : ∀ s ∈ st.H, ∀ i < k,
      {p : SubBlock k | GoodSubBlock k Y u (s ⊔ SubBlock.tetris^[i] p)} ∈ u k := by
    intro s hs i hik
    obtain ⟨hs_le, hs_good⟩ := st.hH_good s hs
    let j := k - i
    have hj1 : 1 ≤ j := by omega
    have hjk : j ≤ k := Nat.sub_le k i
    have hpull : ∀ A : Set (SubBlock k), A ∈ u j →
        SubBlock.tetris^[i] ⁻¹' A ∈ u k := fun A hA ↦ by
      rw [← htet i hik, Ultrafilter.mem_map] at hA
      exact hA
    by_cases hsk : s.maxVal = k
    · simp only [GoodSubBlock, hsk, ↓reduceIte] at hs_good
      obtain ⟨_, hs_mem⟩ := hs_good
      have hA_j : {q : SubBlock k | s ⊔ q ∈ Y} ∈ u j :=
        hs_mem j (Finset.mem_Icc.mpr ⟨hj1, hjk⟩)
      have hA_all : ∀ r ∈ Finset.Icc 1 k,
          {q : SubBlock k | {w : SubBlock k | (s ⊔ q) ⊔ w ∈ Y} ∈ u r} ∈ u j := by
        intro r hr
        rw [Finset.mem_Icc] at hr
        let t := max j r
        have htr : {z : SubBlock k | s ⊔ z ∈ Y} ∈ u t :=
          hs_mem t (Finset.mem_Icc.mpr ⟨le_trans hj1 (le_max_left _ _), max_le hjk hr.2⟩)
        rw [← hmul j r hj1 hjk hr.1 hr.2, mem_ufMul_iff] at htr
        convert htr using 2
        ext w
        simp [SubBlock.max_assoc]
      have hB_j : {q : SubBlock k |
          s ⊔ q ∈ Y ∧ ∀ r ∈ Finset.Icc 1 k, {w : SubBlock k | (s ⊔ q) ⊔ w ∈ Y} ∈ u r} ∈ u j :=
        Filter.mem_of_superset
          (Filter.inter_mem hA_j ((Filter.biInter_finset_mem (Finset.Icc 1 k)).mpr hA_all))
          (fun q ⟨hq1, hq2⟩ ↦ ⟨hq1, fun r hr ↦ Set.mem_iInter₂.mp hq2 r hr⟩)
      have hres := Filter.inter_mem (hlayer k hk le_rfl).1 (hpull _ hB_j)
      refine Filter.mem_of_superset hres fun p ⟨hp_max, hp_good⟩ ↦ ?_
      change GoodSubBlock k Y u (s ⊔ SubBlock.tetris^[i] p)
      have hmax : (s ⊔ SubBlock.tetris^[i] p).maxVal = k := by
        rw [SubBlock.maxVal_max, SubBlock.maxVal_tetris_iterate, hsk, hp_max]
        omega
      simp only [GoodSubBlock, hmax, ↓reduceIte]
      exact hp_good
    · simp only [GoodSubBlock, hsk, ↓reduceIte] at hs_good
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · have hA_all : ∀ r ∈ Finset.Icc 1 k,
            {q : SubBlock k | {w : SubBlock k | (s ⊔ q) ⊔ w ∈ Y} ∈ u r} ∈ u k := by
          intro r hr
          rw [Finset.mem_Icc] at hr
          have h1 : ufMul (u k) (u r) = u k := by
            rw [hmul k r hk le_rfl hr.1 hr.2, Nat.max_eq_left hr.2]
          have hmem : {z : SubBlock k | s ⊔ z ∈ Y} ∈ ufMul (u k) (u r) := by rwa [h1]
          rw [mem_ufMul_iff] at hmem
          convert hmem using 2
          ext w
          simp [SubBlock.max_assoc]
        have hB_k : {q : SubBlock k |
            s ⊔ q ∈ Y ∧ ∀ r ∈ Finset.Icc 1 k, {w : SubBlock k | (s ⊔ q) ⊔ w ∈ Y} ∈ u r} ∈ u k :=
          Filter.mem_of_superset
            (Filter.inter_mem hs_good ((Filter.biInter_finset_mem (Finset.Icc 1 k)).mpr hA_all))
            (fun q ⟨hq1, hq2⟩ ↦ ⟨hq1, fun r hr ↦ Set.mem_iInter₂.mp hq2 r hr⟩)
        refine Filter.mem_of_superset (Filter.inter_mem (hlayer k hk le_rfl).1 hB_k)
          fun p ⟨hp_max, hp_good⟩ ↦ ?_
        change GoodSubBlock k Y u (s ⊔ SubBlock.tetris^[0] p)
        have hmax : (s ⊔ SubBlock.tetris^[0] p).maxVal = k := by
          rw [SubBlock.maxVal_max, SubBlock.maxVal_tetris_iterate, hp_max, Nat.sub_zero]
          exact max_eq_right hs_le
        simp only [GoodSubBlock, hmax, ↓reduceIte]
        exact hp_good
      · have h1 : ufMul (u j) (u k) = u k := by
          rw [hmul j k hj1 hjk hk le_rfl, Nat.max_eq_right hjk]
        have hmem : {z : SubBlock k | s ⊔ z ∈ Y} ∈ ufMul (u j) (u k) := by rwa [h1]
        rw [mem_ufMul_iff] at hmem
        have hB_j : {q : SubBlock k | {w : SubBlock k | (s ⊔ q) ⊔ w ∈ Y} ∈ u k} ∈ u j := by
          convert hmem using 2
          ext w
          simp [SubBlock.max_assoc]
        refine Filter.mem_of_superset (Filter.inter_mem (hlayer k hk le_rfl).1 (hpull _ hB_j))
          fun p ⟨hp_max, hp_good⟩ ↦ ?_
        change GoodSubBlock k Y u (s ⊔ SubBlock.tetris^[i] p)
        have hmax_lt : (s ⊔ SubBlock.tetris^[i] p).maxVal ≠ k := by
          rw [SubBlock.maxVal_max, SubBlock.maxVal_tetris_iterate, hp_max]
          omega
        simp only [GoodSubBlock, hmax_lt, ↓reduceIte]
        exact hp_good
  let G_pairs : Set (SubBlock k) :=
    ⋂ s ∈ st.H, ⋂ i ∈ Finset.range k,
      {p : SubBlock k | GoodSubBlock k Y u (s ⊔ SubBlock.tetris^[i] p)}
  have hG_pairs : G_pairs ∈ u k :=
    (Filter.biInter_finset_mem st.H).mpr fun s hs ↦
      (Filter.biInter_finset_mem (Finset.range k)).mpr fun i hi ↦
        hgood_pair s hs i (Finset.mem_range.mp hi)
  have hbig : levelSet k k ∩ cofinalSet k st.bound ∩ G_pairs ∈ u k :=
    Filter.inter_mem (Filter.inter_mem (hlayer k hk le_rfl).1 ((hlayer k hk le_rfl).2 st.bound))
      hG_pairs
  obtain ⟨pSub, ⟨hp_max, hp_cof⟩, hp_good⟩ := Ultrafilter.nonempty_of_mem hbig
  have hp_pos : pSub ≠ 0 := SubBlock.maxVal_pos_iff.mp (by rw [hp_max]; exact hk)
  obtain ⟨n₀, hn₀⟩ := pSub.exists_apply_eq_maxVal hp_pos
  let p : FinBlock k := ⟨pSub, hk, ⟨n₀, hn₀.trans hp_max⟩⟩
  refine ⟨p, fun a ha ↦ hp_cof a (FinBlock.support_def p ▸ ha), fun s hs i hik ↦ ?_⟩
  rcases lt_or_eq_of_le hik with hilt | rfl
  · exact Set.mem_iInter₂.mp (Set.mem_iInter₂.mp hp_good s hs) i (Finset.mem_range.mpr hilt)
  · rw [show p.toSubBlock = pSub from rfl, SubBlock.tetris_iterate_eq_zero_of_le le_rfl,
      SubBlock.max_zero]
    exact (st.hH_good s hs).2

private noncomputable def nextState {k : ℕ} (hk : 0 < k) (Y : Set (SubBlock k))
    (u : ℕ → Ultrafilter (SubBlock k))
    (hlayer : ∀ j, 1 ≤ j → j ≤ k → u j ∈ cofinalLayer k j)
    (hmul : ∀ i j, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k → ufMul (u i) (u j) = u (max i j))
    (htet : ∀ i < k, (u k).map (SubBlock.tetris^[i]) = u (k - i))
    (st : StepState k Y u) :
    FinBlock k × StepState k Y u :=
  let h := exists_nextBlock_from_state hk Y u hlayer hmul htet st
  let p := h.choose
  let hp_spec := h.choose_spec
  let H' : Finset (SubBlock k) :=
    st.H.biUnion fun s ↦ (Finset.range (k + 1)).image fun i ↦ s ⊔ SubBlock.tetris^[i] p.toSubBlock
  let bound' : ℕ := max st.bound (p.support.sup id + 1)
  (p, ⟨H', bound', by
    intro s' hs'
    rcases Finset.mem_biUnion.mp hs' with ⟨s, hsH, hs'⟩
    rcases Finset.mem_image.mp hs' with ⟨i, hi, rfl⟩
    have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact ⟨by simp [(st.hH_good s hsH).1], hp_spec.2 s hsH i hi_le⟩,
    by
      intro s' hs' a ha
      rcases Finset.mem_biUnion.mp hs' with ⟨s, hsH, hs'⟩
      rcases Finset.mem_image.mp hs' with ⟨i, _, rfl⟩
      rw [SubBlock.support_max, Finset.mem_union] at ha
      rcases ha with ha_s | ha_p
      · exact lt_of_lt_of_le (st.hH_bound s hsH a ha_s) (le_max_left _ _)
      · have ha_supp : a ∈ p.support := by
          rw [FinBlock.support_def]
          exact SubBlock.support_tetris_iterate_subset _ _ ha_p
        exact lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) ha_supp))
          (le_max_right _ _),
    by
      refine Finset.mem_biUnion.mpr ⟨0, st.hH_zero, Finset.mem_image.mpr
        ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), ?_⟩⟩
      rw [SubBlock.tetris_iterate_eq_zero_of_le le_rfl, SubBlock.max_zero]⟩)

private lemma exists_blockSeq_span_subset_of_mem_cofinal {k : ℕ} (hk : 0 < k)
    (Y : Set (SubBlock k)) (u : ℕ → Ultrafilter (SubBlock k))
    (hlayer : ∀ j, 1 ≤ j → j ≤ k → u j ∈ cofinalLayer k j)
    (hmul : ∀ i j, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k → ufMul (u i) (u j) = u (max i j))
    (htet : ∀ i < k, (u k).map (SubBlock.tetris^[i]) = u (k - i))
    (hY : Y ∈ u k) :
    ∃ Q : BlockSeq k, ∀ q ∈ Q.span, q.toSubBlock ∈ Y := by
  let st0 : StepState k Y u :=
    ⟨{0}, 0, fun s hs ↦ by
      rw [Finset.mem_singleton] at hs; subst hs
      refine ⟨by simp, ?_⟩
      have hne : (0 : SubBlock k).maxVal ≠ k := by simp; omega
      simp only [GoodSubBlock, hne, ↓reduceIte, SubBlock.zero_max]
      exact hY,
      fun s hs a ha ↦ by rw [Finset.mem_singleton] at hs; subst hs; simp at ha,
      Finset.mem_singleton_self 0⟩
  let seqState : ℕ → StepState k Y u := Nat.rec st0 (fun _ st ↦
    (nextState hk Y u hlayer hmul htet st).2)
  let seqBlock : ℕ → FinBlock k := fun n ↦
    (nextState hk Y u hlayer hmul htet (seqState n)).1
  have hblock_bound : ∀ n : ℕ, ∀ a ∈ (seqBlock n).support, (seqState n).bound ≤ a :=
    fun n ↦ (exists_nextBlock_from_state hk Y u hlayer hmul htet (seqState n)).choose_spec.1
  have hnext_bound : ∀ n : ℕ, ∀ a ∈ (seqBlock n).support, a < (seqState (n + 1)).bound := by
    intro n a ha
    change a < max (seqState n).bound ((seqBlock n).support.sup id + 1)
    exact lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)) (le_max_right _ _)
  have hadj : ∀ n : ℕ, (seqBlock n).BlockLt (seqBlock (n + 1)) := fun n ↦
    FinBlock.blockLt_iff.mpr fun a ha b hb ↦
      lt_of_lt_of_le (hnext_bound n a ha) (hblock_bound (n + 1) b hb)
  let Q : BlockSeq k :=
    { seq := seqBlock
      strictMono_support := fun {i j} hij ↦ by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij; clear hij
        induction d with
        | zero => exact hadj i
        | succ d ih => exact ih.trans (hadj (i + d + 1)) }
  have htake_mem : ∀ n : ℕ, ∀ exp : Fin n → ℕ, (Q.take n).comb exp ∈ (seqState n).H := by
    intro n
    induction n with
    | zero =>
      intro exp
      have hcomb0 : (Q.take 0).comb exp = 0 := by
        ext x; rw [FinBlockSeq.comb_apply, SubBlock.zero_apply]; simp
      rw [hcomb0]
      exact (seqState 0).hH_zero
    | succ n ih =>
      intro exp
      let exp' : Fin n → ℕ := fun i ↦ exp i.castSucc
      let s : SubBlock k := (Q.take n).comb exp'
      let i : ℕ := min (exp (Fin.last n)) k
      have hsH : s ∈ (seqState n).H := ih exp'
      have hcomb_eq : (Q.take (n + 1)).comb exp =
          s ⊔ SubBlock.tetris^[i] (seqBlock n).toSubBlock := by
        ext x
        rw [FinBlockSeq.comb_apply, SubBlock.max_apply, FinBlockSeq.comb_apply,
          SubBlock.tetris_iterate_apply, Fin.sum_univ_castSucc]
        simp only [BlockSeq.take_apply]
        change ∑ r : Fin n, (Q r.1 x - exp' r) + (Q n x - exp (Fin.last n)) =
          max (∑ r : Fin n, (Q r.1 x - exp' r)) ((seqBlock n) x - min (exp (Fin.last n)) k)
        have hQ_n : Q n = seqBlock n := rfl
        rw [hQ_n]
        by_cases hx : x ∈ (seqBlock n).support
        · have hzero : ∀ r : Fin n, Q r.1 x = 0 := fun r ↦ by
            by_contra hnz
            have hr_supp : x ∈ (Q r.1).support := FinBlock.mem_support_iff.mpr hnz
            exact Nat.lt_irrefl x (FinBlock.blockLt_iff.mp (Q.blockLt_of_lt r.2) x hr_supp x hx)
          have hsum0 : ∑ r : Fin n, (Q r.1 x - exp' r) = 0 :=
            Finset.sum_eq_zero fun r _ ↦ by simp [hzero r]
          have hle := (seqBlock n).apply_le x
          rw [hsum0, Nat.zero_add, Nat.zero_max]
          omega
        · rw [FinBlock.mem_support_iff, not_not] at hx
          have hle := (seqBlock n).apply_le x
          simp [hx]
      rw [hcomb_eq]
      exact Finset.mem_biUnion.mpr ⟨s, hsH, Finset.mem_image.mpr
        ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _)), rfl⟩⟩
  refine ⟨Q, fun q hq ↦ ?_⟩
  obtain ⟨N, hqN⟩ := BlockSeq.mem_span_iff.mp hq
  obtain ⟨exp, _, hq_eq⟩ := FinBlockSeq.mem_span_iff.mp hqN
  have hmem : q.toSubBlock ∈ (seqState N).H := hq_eq ▸ htake_mem N exp
  have hgood := ((seqState N).hH_good q.toSubBlock hmem).2
  simp only [GoodSubBlock, q.maxVal_toSubBlock, ↓reduceIte] at hgood
  exact hgood.1

end RamseyProof

/-- **Gowers' $\mathrm{FIN}_k$ Ramsey Theorem** (Gowers 1992; Todorčević 2010): for any
`k : ℕ`, any infinite block sequence `P : BlockSeq k`, and any subset `X : Set (FinBlock k)`,
there exists a block subsequence `Q ≤ P` such that either `Q.span ⊆ X` or `Q.span ⊆ Xᶜ`. -/
theorem exists_subseq_span_subset_or_compl {k : ℕ} (P : BlockSeq k) (X : Set (FinBlock k)) :
    ∃ Q : BlockSeq k, Q.IsSubseq P ∧ (Q.span ⊆ X ∨ Q.span ⊆ Xᶜ) := by
  have hk : 0 < k := (P 0).pos
  obtain ⟨u, hlayer, hmul, htet⟩ := exists_tower_subblock hk
  let Y₁ : Set (SubBlock k) :=
    {s : SubBlock k | ∃ p : FinBlock k, p.toSubBlock = s ∧ P.pullbackFinBlock p ∈ X}
  let Y₂ : Set (SubBlock k) :=
    {s : SubBlock k | ∃ p : FinBlock k, p.toSubBlock = s ∧ P.pullbackFinBlock p ∈ Xᶜ}
  rcases (u k).mem_or_compl_mem Y₁ with hY₁ | hY₁c
  · obtain ⟨R, hR⟩ := exists_blockSeq_span_subset_of_mem_cofinal hk Y₁ u hlayer hmul htet hY₁
    refine ⟨P.pullbackSeq R, P.pullbackSeq_isSubseq R, Or.inl ?_⟩
    intro q hq
    obtain ⟨r, hr, rfl⟩ := P.span_pullbackSeq_subset R hq
    obtain ⟨r', hr'_eq, hr'⟩ := hR r hr
    cases FinBlock.toSubBlock_injective hr'_eq
    exact hr'
  · have hY₂ : Y₂ ∈ u k := by
      refine Filter.mem_of_superset (Filter.inter_mem (hlayer k hk le_rfl).1 hY₁c)
        fun s ⟨hs_max, hs_not⟩ ↦ ?_
      have hs_pos : s ≠ 0 := SubBlock.maxVal_pos_iff.mp (by rw [hs_max]; exact hk)
      obtain ⟨n₀, hn₀⟩ := s.exists_apply_eq_maxVal hs_pos
      let p : FinBlock k := ⟨s, hk, ⟨n₀, hn₀.trans hs_max⟩⟩
      refine ⟨p, rfl, ?_⟩
      intro hmem
      exact hs_not ⟨p, rfl, hmem⟩
    obtain ⟨R, hR⟩ := exists_blockSeq_span_subset_of_mem_cofinal hk Y₂ u hlayer hmul htet hY₂
    refine ⟨P.pullbackSeq R, P.pullbackSeq_isSubseq R, Or.inr ?_⟩
    intro q hq
    obtain ⟨r, hr, rfl⟩ := P.span_pullbackSeq_subset R hq
    obtain ⟨r', hr'_eq, hr'⟩ := hR r hr
    cases FinBlock.toSubBlock_injective hr'_eq
    exact hr'

/-- Ideal-partition form of Gowers' $\mathrm{FIN}_k$ Ramsey Theorem: if `P.span ⊆ X ∪ Y`, then
some subsequence `Q ≤ P` satisfies `Q.span ⊆ X` or `Q.span ⊆ Y`. -/
theorem exists_subseq_span_subset_mem_of_span_subset_union {k : ℕ} {P : BlockSeq k}
    {X Y : Set (FinBlock k)} (hP : P.span ⊆ X ∪ Y) :
    ∃ Q : BlockSeq k, Q.IsSubseq P ∧ (Q.span ⊆ X ∨ Q.span ⊆ Y) := by
  obtain ⟨Q, hQP, hX | hXc⟩ := exists_subseq_span_subset_or_compl P X
  · exact ⟨Q, hQP, Or.inl hX⟩
  · refine ⟨Q, hQP, Or.inr fun q hq ↦ ?_⟩
    rcases hP (hQP.span_subset hq) with h | h
    · exact False.elim (hXc hq h)
    · exact h

/-- Finite-coloring version of Gowers' $\mathrm{FIN}_k$ Ramsey Theorem: every finite coloring
`c : FinBlock k → Fin m` admits a subsequence `Q ≤ P` monochromatic on `Q.span`. -/
theorem exists_subseq_span_monochromatic {k m : ℕ} (P : BlockSeq k) (c : FinBlock k → Fin m) :
    ∃ Q : BlockSeq k, Q.IsSubseq P ∧ ∃ i : Fin m, ∀ p ∈ Q.span, c p = i := by
  induction m generalizing P with
  | zero => exact Fin.elim0 (c (P 0))
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      exact ⟨P, BlockSeq.IsSubseq.refl P, 0, fun p _ ↦ Fin.eq_zero _⟩
    · let X : Set (FinBlock k) := {p : FinBlock k | c p = 0}
      obtain ⟨Q₁, hQ₁P, hX | hXc⟩ := exists_subseq_span_subset_or_compl P X
      · exact ⟨Q₁, hQ₁P, 0, fun p hp ↦ hX hp⟩
      · let c' : FinBlock k → Fin m := fun p ↦
          if h0 : (c p).1 = 0 then ⟨0, Nat.pos_of_ne_zero hm⟩ else ⟨(c p).1 - 1, by omega⟩
        obtain ⟨Q₂, hQ₂Q₁, i', hi'⟩ := ih Q₁ c'
        refine ⟨Q₂, hQ₂Q₁.trans hQ₁P, i'.succ, fun p hp ↦ ?_⟩
        have hp_not0 : c p ≠ 0 := hXc (hQ₂Q₁.span_subset hp)
        have hp_val_ne0 : (c p).1 ≠ 0 := fun h ↦ hp_not0 (Fin.ext h)
        have hc' := hi' p hp
        dsimp only [c'] at hc'
        split_ifs at hc' with h0
        · exact False.elim (hp_val_ne0 h0)
        · apply Fin.ext
          have hval := congrArg Fin.val hc'
          change (c p).1 - 1 = i'.1 at hval
          change (c p).1 = i'.1 + 1
          omega

/-- Hindman's finite unions theorem as the `k = 1` specialization of Gowers' $\mathrm{FIN}_k$
Ramsey Theorem. -/
theorem exists_subseq_span_subset_or_compl_one (P : BlockSeq 1) (X : Set (FinBlock 1)) :
    ∃ Q : BlockSeq 1, Q.IsSubseq P ∧ (Q.span ⊆ X ∨ Q.span ⊆ Xᶜ) :=
  exists_subseq_span_subset_or_compl P X

/-- Every finite block sequence `P : FinBlockSeq k N` generates a finite span `P.span`. -/
theorem FinBlockSeq.span_finite {k N : ℕ} (P : FinBlockSeq k N) : P.span.Finite := by
  have hsub : FinBlock.toSubBlock '' P.span ⊆
      Set.range (fun exp : Fin N → Fin (k + 1) ↦ P.comb (fun n ↦ (exp n).1)) := by
    rintro s ⟨p, hp, rfl⟩
    obtain ⟨exp, hexp_le, _, hp_eq⟩ := FinBlockSeq.mem_span_iff_le_k.mp hp
    exact ⟨fun n ↦ ⟨exp n, Nat.lt_succ_of_le (hexp_le n)⟩, hp_eq.symm⟩
  exact Set.Finite.of_finite_image
    ((Set.finite_range _).subset hsub) FinBlock.toSubBlock_injective.injOn

/-- Sharpness against finite block sequences: for any `k ≥ 1`, there exist a finite block
sequence `P : FinBlockSeq k 2` and a partition `X` of `FinBlock k` such that `P.span` is
neither contained in `X` nor in `Xᶜ`, and no infinite block sequence `Q` satisfies
`Q.span ⊆ P.span`. -/
theorem exists_not_finBlockSeq_span_monochromatic {k : ℕ} (hk : 0 < k) :
    ∃ (P : FinBlockSeq k 2) (X : Set (FinBlock k)),
      ¬ (P.span ⊆ X ∨ P.span ⊆ Xᶜ) ∧ ∀ Q : BlockSeq k, ¬ Q.span ⊆ P.span := by
  let P : FinBlockSeq k 2 := (BlockSeq.singletonSeq k hk).take 2
  let X : Set (FinBlock k) := {P 0}
  refine ⟨P, X, ?_, fun Q hQP ↦ Q.span_infinite (P.span_finite.subset hQP)⟩
  rintro (hX | hXc)
  · have h1X : P 1 ∈ X := hX (P.mem_span_self 1)
    have hlt : (P 0).BlockLt (P 1) := P.blockLt_of_lt (show (0 : Fin 2) < 1 by decide)
    exact hlt.ne (Set.mem_singleton_iff.mp h1X).symm
  · exact hXc (P.mem_span_self 0) rfl

/-- Sharpness against infinite color palettes: for every `k : ℕ`, there exists an explicit
`ℕ`-valued coloring on `FinBlock k` with no monochromatic infinite block sequence `Q`. -/
theorem exists_natColoring_no_monochromatic_subseq (k : ℕ) :
    ∃ c : FinBlock k → ℕ, ∀ (Q : BlockSeq k) (i : ℕ), ¬ ∀ p ∈ Q.span, c p = i := by
  refine ⟨fun p ↦ p.support.min' p.support_nonempty, fun Q i hconst ↦ ?_⟩
  have h0 : Q 0 ∈ Q.span := Q.mem_span_self 0
  have h1 : Q 1 ∈ Q.span := Q.mem_span_self 1
  have hlt : (Q 0).support.max' (Q 0).support_nonempty <
      (Q 1).support.min' (Q 1).support_nonempty :=
    (FinBlock.BlockLt.iff_max'_lt_min' _ _).mp (Q.blockLt_of_lt Nat.zero_lt_one)
  have hmin : (Q 0).support.min' (Q 0).support_nonempty ≤
      (Q 0).support.max' (Q 0).support_nonempty :=
    Finset.min'_le _ _ (Finset.max'_mem _ (Q 0).support_nonempty)
  have hne : (Q 0).support.min' (Q 0).support_nonempty ≠
      (Q 1).support.min' (Q 1).support_nonempty := Nat.ne_of_lt (lt_of_le_of_lt hmin hlt)
  exact hne ((hconst (Q 0) h0).trans (hconst (Q 1) h1).symm)

end Combinatorics
