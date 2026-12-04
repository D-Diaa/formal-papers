module

public import PaperLib.Combinatorics.HypergraphMatching.DiracThresholds
public import PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds

/-!
# Parity-Barrier Involution Discrepancy and the Erdős–Gallai Matching Theorem

This module proves two exact combinatorial pillars of uniform hypergraph matching theory:
1. The **pair-swapping involution discrepancy bound** (`abs_two_mul_odd_inter_sub_choose_le` and
   `abs_two_mul_codegree_parityBarrierHypergraph_sub_le`), bounding
   $|2\,\deg_{H_0}(S) - \binom{n-d}{k-d}|$ by paired binomial sums and implying
   $\delta_d(H_0(k, n)) = (\frac{1}{2} - o(1))\binom{n-d}{k-d}$.
2. The **exact Erdős–Gallai graph matching theorem** (`erdos_gallai_matching_bound`,
   `integralDiracThreshold_zero_two_eq`, `erdosMatchingConjectureFor_two`) for $2$-uniform
   hypergraphs via the Gallai–Edmonds structure theorem (`SimpleGraph.gallai_edmonds_structure`).

## Main declarations

- `TauCeti.UniformHypergraph.abs_two_mul_odd_inter_sub_choose_le`: quantitative pair-swapping
  involution bound on odd-intersection $r$-subsets.
- `TauCeti.UniformHypergraph.abs_two_mul_codegree_parityBarrierHypergraph_sub_le`: specialization
  to $d$-codegrees of `parityBarrierHypergraph k n A`.
- `TauCeti.UniformHypergraph.erdos_gallai_matching_bound`: exact upper bound on `#H.edges` when
  `H.matchingNum < s` for $2$-uniform hypergraphs.
- `TauCeti.UniformHypergraph.integralDiracThreshold_zero_two_eq`,
  `TauCeti.UniformHypergraph.erdosMatchingConjectureFor_two`: exact formula for $m_0^s(2, n)$
  establishing the Erdős Matching Conjecture at $k = 2$.
-/

@[expose] public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### 1. Quantitative pair-swapping involution bound on the parity barrier -/

section ParityInvolution

private def pairSwapAt {V : Type*} [DecidableEq V] {p : ℕ}
    (a b : Fin p ↪ V) (i : Fin p) (f : Finset V) : Finset V :=
  if a i ∈ f then insert (b i) (f.erase (a i)) else insert (a i) (f.erase (b i))

private lemma pairSwap_active_half {V : Type*} [DecidableEq V]
    {U A' : Finset V} {r p : ℕ} (hAU : A' ⊆ U)
    (a b : Fin p ↪ V) (haA : ∀ i, a i ∈ A') (hbB : ∀ i, b i ∈ U \ A')
    (hab_ne : ∀ i j, a i ≠ b j) :
    let Act := (U.powersetCard r).filter fun f ↦ ∃ i : Fin p, (a i ∈ f ↔ b i ∉ f)
    2 * #(Act.filter fun f ↦ Odd #(f ∩ A')) = #Act := by
  intro Act
  have hpart := card_filter_add_card_filter_not (s := Act) (fun f ↦ Odd #(f ∩ A'))
  suffices hbij : #(Act.filter fun f ↦ Odd #(f ∩ A')) =
      #(Act.filter fun f ↦ ¬ Odd #(f ∩ A')) by omega
  let firstIdx (f : Finset V) (hf : ∃ i : Fin p, (a i ∈ f ↔ b i ∉ f)) : Fin p :=
    ((univ : Finset (Fin p)).filter fun i ↦ (a i ∈ f ↔ b i ∉ f)).min'
      (let ⟨i, hi⟩ := hf; ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩)
  have hswap_props : ∀ (f : Finset V) (hfA : f ∈ Act),
      let i₀ := firstIdx f (mem_filter.mp hfA).2
      ∃ hmem : pairSwapAt a b i₀ f ∈ Act,
        firstIdx (pairSwapAt a b i₀ f) (mem_filter.mp hmem).2 = i₀ ∧
        pairSwapAt a b i₀ (pairSwapAt a b i₀ f) = f ∧
        (Odd #(pairSwapAt a b i₀ f ∩ A') ↔ ¬ Odd #(f ∩ A')) := by
    intro f hfA i₀
    let S_act := (univ : Finset (Fin p)).filter fun i ↦ (a i ∈ f ↔ b i ∉ f)
    have hSne : S_act.Nonempty :=
      let ⟨i, hi⟩ := (mem_filter.mp hfA).2; ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
    have hi₀ : a i₀ ∈ f ↔ b i₀ ∉ f := (mem_filter.mp (min'_mem S_act hSne)).2
    have hother : ∀ j : Fin p, j ≠ i₀ →
        (a j ∈ pairSwapAt a b i₀ f ↔ a j ∈ f) ∧ (b j ∈ pairSwapAt a b i₀ f ↔ b j ∈ f) := by
      intro j hj
      have hja : a j ≠ a i₀ := fun h ↦ hj (a.injective h)
      have hjb : b j ≠ b i₀ := fun h ↦ hj (b.injective h)
      dsimp only [pairSwapAt]
      split_ifs <;> simp [hja, hjb, hab_ne j i₀, (hab_ne i₀ j).symm]
    have hswap_act : ∀ j : Fin p,
        (a j ∈ pairSwapAt a b i₀ f ↔ b j ∉ pairSwapAt a b i₀ f) ↔ (a j ∈ f ↔ b j ∉ f) := by
      intro j
      by_cases hj : j = i₀
      · rw [hj]
        have hlhs : a i₀ ∈ pairSwapAt a b i₀ f ↔ b i₀ ∉ pairSwapAt a b i₀ f := by
          dsimp only [pairSwapAt]
          split_ifs <;> simp [hab_ne i₀ i₀, (hab_ne i₀ i₀).symm]
        exact iff_of_true hlhs hi₀
      · rw [(hother j hj).1, (hother j hj).2]
    have hmemAct : pairSwapAt a b i₀ f ∈ Act := by
      rcases mem_powersetCard.mp (mem_filter.mp hfA).1 with ⟨hfU, hfc⟩
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩,
        ⟨i₀, (hswap_act i₀).mpr hi₀⟩⟩
      · dsimp only [pairSwapAt] at hx
        split_ifs at hx with hai
        · rcases mem_insert.mp hx with rfl | hxe
          · exact sdiff_subset (hbB i₀)
          · exact hfU (mem_of_mem_erase hxe)
        · rcases mem_insert.mp hx with rfl | hxe
          · exact hAU (haA i₀)
          · exact hfU (mem_of_mem_erase hxe)
      · dsimp only [pairSwapAt]
        split_ifs with hai
        · have hbi : b i₀ ∉ f := hi₀.mp hai
          rw [card_insert_of_notMem (fun h ↦ hbi (mem_of_mem_erase h)), card_erase_of_mem hai,
            Nat.sub_add_cancel (card_pos.mpr ⟨a i₀, hai⟩), hfc]
        · have hbi : b i₀ ∈ f := Decidable.byContradiction fun hnb ↦ hai (hi₀.mpr hnb)
          rw [card_insert_of_notMem (fun h ↦ hai (mem_of_mem_erase h)), card_erase_of_mem hbi,
            Nat.sub_add_cancel (card_pos.mpr ⟨b i₀, hbi⟩), hfc]
    refine ⟨hmemAct, ?_, ?_, ?_⟩
    · have hS_eq : ((univ : Finset (Fin p)).filter fun j ↦
          (a j ∈ pairSwapAt a b i₀ f ↔ b j ∉ pairSwapAt a b i₀ f)) = S_act := by
        ext j; simp only [mem_filter, mem_univ, true_and, S_act, hswap_act j]
      dsimp only [firstIdx]; congr 1
    · dsimp only [pairSwapAt]
      split_ifs with hai h1 h2
      · exfalso
        rcases mem_insert.mp h1 with hEq | hmem
        · exact hab_ne i₀ i₀ hEq
        · exact notMem_erase _ _ hmem
      · have hbi : b i₀ ∉ f := hi₀.mp hai
        ext x; simp only [mem_insert, mem_erase]
        by_cases hxa : x = a i₀
        · subst hxa; simp [hai, (hab_ne i₀ i₀)]
        · by_cases hxb : x = b i₀
          · subst hxb; simp [hbi, hxa]
          · simp [hxa, hxb]
      · have hbi : b i₀ ∈ f := Decidable.byContradiction fun hnb ↦ hai (hi₀.mpr hnb)
        ext x; simp only [mem_insert, mem_erase]
        by_cases hxb : x = b i₀
        · subst hxb; simp [hbi, (hab_ne i₀ i₀).symm]
        · by_cases hxa : x = a i₀
          · subst hxa; simp [hai, hxb]
          · simp [hxa, hxb]
      · exfalso; exact h2 (mem_insert_self _ _)
    · have hb_notA : b i₀ ∉ A' := (mem_sdiff.mp (hbB i₀)).2
      dsimp only [pairSwapAt]
      split_ifs with hai
      · have hEq : insert (b i₀) (f.erase (a i₀)) ∩ A' = (f ∩ A').erase (a i₀) := by
          ext x; simp only [mem_inter, mem_insert, mem_erase]
          exact ⟨fun ⟨h, hxA⟩ ↦ h.elim (fun hxb ↦ absurd (hxb ▸ hxA) hb_notA)
            (fun ⟨hne, hxf⟩ ↦ ⟨hne, hxf, hxA⟩), fun ⟨hne, hxf, hxA⟩ ↦ ⟨Or.inr ⟨hne, hxf⟩, hxA⟩⟩
        rw [hEq, card_erase_of_mem (mem_inter.mpr ⟨hai, haA i₀⟩)]
        have hpos : 1 ≤ #(f ∩ A') := card_pos.mpr ⟨a i₀, mem_inter.mpr ⟨hai, haA i₀⟩⟩
        rw [Nat.odd_iff, Nat.odd_iff]; omega
      · have hEq : insert (a i₀) (f.erase (b i₀)) ∩ A' = insert (a i₀) (f ∩ A') := by
          ext x; simp only [mem_inter, mem_insert, mem_erase]
          exact ⟨fun ⟨h, hxA⟩ ↦ h.elim Or.inl (fun ⟨_, hxf⟩ ↦ Or.inr ⟨hxf, hxA⟩),
            fun h ↦ h.elim (fun hxa ↦ ⟨Or.inl hxa, hxa ▸ haA i₀⟩)
              (fun ⟨hxf, hxA⟩ ↦ ⟨Or.inr ⟨fun hxb ↦ hb_notA (hxb ▸ hxA), hxf⟩, hxA⟩)⟩
        rw [hEq, card_insert_of_notMem (fun h ↦ hai (mem_inter.mp h).1)]
        rw [Nat.odd_iff, Nat.odd_iff]; omega
  refine card_bij (fun f hf ↦ pairSwapAt a b (firstIdx f (mem_filter.mp (mem_filter.mp hf).1).2) f)
    ?_ ?_ ?_
  · intro f hf
    rcases mem_filter.mp hf with ⟨hfA, hodd⟩
    rcases hswap_props f hfA with ⟨hmem, _, _, hflip⟩
    exact mem_filter.mpr ⟨hmem, fun h ↦ hflip.mp h hodd⟩
  · intro f₁ hf₁ f₂ hf₂ hEq
    rcases hswap_props f₁ (mem_filter.mp hf₁).1 with ⟨hm₁, hidx₁, hinv₁, _⟩
    rcases hswap_props f₂ (mem_filter.mp hf₂).1 with ⟨hm₂, hidx₂, hinv₂, _⟩
    have hfirst_congr : ∀ {g₁ g₂ : Finset V}
        (p₁ : ∃ i, a i ∈ g₁ ↔ b i ∉ g₁) (p₂ : ∃ i, a i ∈ g₂ ↔ b i ∉ g₂),
        g₁ = g₂ → firstIdx g₁ p₁ = firstIdx g₂ p₂ := by
      rintro g _ p₁ p₂ rfl; rfl
    have hidEq : firstIdx f₁ (mem_filter.mp (mem_filter.mp hf₁).1).2 =
        firstIdx f₂ (mem_filter.mp (mem_filter.mp hf₂).1).2 := by
      rw [← hidx₁, ← hidx₂]
      exact hfirst_congr (mem_filter.mp hm₁).2 (mem_filter.mp hm₂).2 hEq
    calc f₁ = pairSwapAt a b (firstIdx f₁ (mem_filter.mp (mem_filter.mp hf₁).1).2)
                (pairSwapAt a b (firstIdx f₁ (mem_filter.mp (mem_filter.mp hf₁).1).2) f₁) :=
          hinv₁.symm
      _ = pairSwapAt a b (firstIdx f₂ (mem_filter.mp (mem_filter.mp hf₂).1).2)
            (pairSwapAt a b (firstIdx f₂ (mem_filter.mp (mem_filter.mp hf₂).1).2) f₂) := by
          rw [hEq, hidEq]
      _ = f₂ := hinv₂
  · intro g hg
    rcases mem_filter.mp hg with ⟨hgA, heven⟩
    rcases hswap_props g hgA with ⟨hmem, hidx, hinv, hflip⟩
    refine ⟨pairSwapAt a b (firstIdx g (mem_filter.mp hgA).2) g,
      mem_filter.mpr ⟨hmem, Decidable.byContradiction fun hnodd ↦
        heven (by have := hflip.not.mp hnodd; push Not at this; exact this)⟩, ?_⟩
    rw [hidx, hinv]

private lemma pairSwap_inv_card_le {V : Type*} [DecidableEq V]
    {U : Finset V} {r p q : ℕ} (a b : Fin p ↪ V)
    (hab_ne : ∀ i j, a i ≠ b j)
    (hR_card : #(U \ (univ.image a ∪ univ.image b)) = q) :
    #((U.powersetCard r).filter fun f ↦ ¬ ∃ i : Fin p, (a i ∈ f ↔ b i ∉ f)) ≤
      ∑ j ∈ range (r / 2 + 1), p.choose j * q.choose (r - 2 * j) := by
  let M_set : Finset V := univ.image a ∪ univ.image b
  let R : Finset V := U \ M_set
  let Inv := (U.powersetCard r).filter fun f ↦ ¬ ∃ i : Fin p, (a i ∈ f ↔ b i ∉ f)
  let pairOf (f : Finset V) : Finset (Fin p) := univ.filter fun i ↦ a i ∈ f
  have hInv_eq : ∀ f ∈ Inv,
      f = ((pairOf f).image a ∪ (pairOf f).image b) ∪ (f ∩ R) ∧
        2 * #(pairOf f) + #(f ∩ R) = r := by
    intro f hf
    rcases mem_filter.mp hf with ⟨hfp, hno⟩
    rcases mem_powersetCard.mp hfp with ⟨hfU, hfc⟩
    push Not at hno
    have hab_iff : ∀ i : Fin p, a i ∈ f ↔ b i ∈ f := fun i ↦ by have := hno i; tauto
    have hf_eq : f = ((pairOf f).image a ∪ (pairOf f).image b) ∪ (f ∩ R) := by
      ext x
      simp only [mem_union, mem_image, mem_filter, mem_univ, true_and, mem_inter, R, mem_sdiff,
        M_set, pairOf]
      constructor
      · intro hxf
        by_cases hxM : (∃ i, a i = x) ∨ ∃ i, b i = x
        · rcases hxM with ⟨i, rfl⟩ | ⟨i, rfl⟩
          · exact Or.inl (Or.inl ⟨i, hxf, rfl⟩)
          · exact Or.inl (Or.inr ⟨i, (hab_iff i).mpr hxf, rfl⟩)
        · exact Or.inr ⟨hxf, hfU hxf, hxM⟩
      · rintro ((⟨i, hai, rfl⟩ | ⟨i, hai, rfl⟩) | ⟨hxf, _⟩)
        · exact hai
        · exact (hab_iff i).mp hai
        · exact hxf
    have hd1 : Disjoint ((pairOf f).image a) ((pairOf f).image b) := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases mem_image.mp hx₁ with ⟨i, _, rfl⟩
      rcases mem_image.mp hx₂ with ⟨j, _, hj⟩
      exact hab_ne i j hj.symm
    have hd2 : Disjoint ((pairOf f).image a ∪ (pairOf f).image b) (f ∩ R) := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have hxM : x ∈ M_set := by
        rcases mem_union.mp hx₁ with h | h
        · rcases mem_image.mp h with ⟨i, _, rfl⟩
          exact mem_union_left _ (mem_image_of_mem a (mem_univ i))
        · rcases mem_image.mp h with ⟨i, _, rfl⟩
          exact mem_union_right _ (mem_image_of_mem b (mem_univ i))
      exact (mem_sdiff.mp (mem_inter.mp hx₂).2).2 hxM
    have hcard_eq : #f = 2 * #(pairOf f) + #(f ∩ R) := by
      conv_lhs => rw [hf_eq]
      rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1,
        card_image_of_injective _ a.injective, card_image_of_injective _ b.injective]
      omega
    exact ⟨hf_eq, hcard_eq.symm.trans hfc⟩
  let Target := (range (r / 2 + 1)).biUnion fun j ↦
    ((univ : Finset (Fin p)).powersetCard j) ×ˢ (R.powersetCard (r - 2 * j))
  have hTarget_card : #Target ≤ ∑ j ∈ range (r / 2 + 1), p.choose j * q.choose (r - 2 * j) := by
    refine card_biUnion_le.trans (le_of_eq ?_)
    refine sum_congr rfl fun j _ ↦ ?_
    rw [card_product, card_powersetCard, card_powersetCard, card_univ, Fintype.card_fin, hR_card]
  refine (card_le_card_of_injOn (fun f ↦ (pairOf f, f ∩ R)) ?_ ?_).trans hTarget_card
  · intro f hf
    rcases hInv_eq f hf with ⟨_, hsum⟩
    refine mem_biUnion.mpr ⟨#(pairOf f), mem_range.mpr (by omega), mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _, rfl⟩,
        mem_powersetCard.mpr ⟨inter_subset_right, by dsimp only; omega⟩⟩⟩
  · intro f₁ hf₁ f₂ hf₂ hEq
    rcases Prod.mk.inj hEq with ⟨hP, hREq⟩
    rw [(hInv_eq f₁ hf₁).1, (hInv_eq f₂ hf₂).1, hP, hREq]

private lemma exists_pair_embeddings {V : Type*} [DecidableEq V]
    {U A' : Finset V} (hAU : A' ⊆ U) :
    let p := min #A' #(U \ A')
    let q := max #A' #(U \ A') - min #A' #(U \ A')
    ∃ (a b : Fin p ↪ V),
      (∀ i, a i ∈ A') ∧ (∀ i, b i ∈ U \ A') ∧ (∀ i j, a i ≠ b j) ∧
      #(U \ (univ.image a ∪ univ.image b)) = q := by
  intro p q
  let B' := U \ A'
  have hdisjAB : Disjoint A' B' := disjoint_sdiff_self_right
  have hcardU : #A' + #B' = #U := by
    dsimp only [B']
    rw [card_sdiff_of_subset hAU]
    exact Nat.add_sub_of_le (card_le_card hAU)
  let eA : ↥A' ≃ Fin #A' := A'.equivFin
  let eB : ↥B' ≃ Fin #B' := B'.equivFin
  let a : Fin p ↪ V :=
    ⟨fun i ↦ (eA.symm (Fin.castLE (min_le_left _ _) i)).1, fun i₁ i₂ h ↦
      Fin.castLE_injective _ (eA.symm.injective (Subtype.ext h))⟩
  let b : Fin p ↪ V :=
    ⟨fun i ↦ (eB.symm (Fin.castLE (min_le_right _ _) i)).1, fun i₁ i₂ h ↦
      Fin.castLE_injective _ (eB.symm.injective (Subtype.ext h))⟩
  have haA : ∀ i : Fin p, a i ∈ A' := fun i ↦ (eA.symm _).2
  have hbB : ∀ i : Fin p, b i ∈ B' := fun i ↦ (eB.symm _).2
  have hab_ne : ∀ i j : Fin p, a i ≠ b j := fun i j h ↦
    Finset.disjoint_left.mp hdisjAB (haA i) (h ▸ hbB j)
  refine ⟨a, b, haA, hbB, hab_ne, ?_⟩
  let M_set : Finset V := univ.image a ∪ univ.image b
  have hM_sub : M_set ⊆ U := union_subset
    (image_subset_iff.mpr fun i _ ↦ hAU (haA i))
    (image_subset_iff.mpr fun i _ ↦ sdiff_subset (hbB i))
  have hM_card : #M_set = 2 * p := by
    have hd : Disjoint (univ.image a) (univ.image b) := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases mem_image.mp hx₁ with ⟨i, _, rfl⟩
      rcases mem_image.mp hx₂ with ⟨j, _, hj⟩
      exact hab_ne i j hj.symm
    rw [card_union_of_disjoint hd, card_image_of_injective _ a.injective,
      card_image_of_injective _ b.injective, card_univ, Fintype.card_fin]
    omega
  change #(U \ M_set) = q
  rw [card_sdiff_of_subset hM_sub, hM_card]
  dsimp only [B'] at hcardU
  dsimp only [p, q]; omega

/-- Pair-swapping involution bound: on any finite set `U` partitioned into `A' ∪ (U \ A')`, the
symmetric discrepancy between `r`-subsets meeting `A'` oddly versus evenly is at most
$\sum_{2j \le r} \binom{\min(|A'|, |U \setminus A'|)}{j}
\binom{||A'| - |U \setminus A'||}{r - 2j}$. -/
theorem abs_two_mul_odd_inter_sub_choose_le {V : Type*} [DecidableEq V]
    (U A' : Finset V) (r : ℕ) (hAU : A' ⊆ U) :
    let B' := U \ A'
    let p := min #A' #B'
    let q := max #A' #B' - min #A' #B'
    |(2 * #((U.powersetCard r).filter fun f ↦ Odd #(f ∩ A')) : ℤ) - ((#U).choose r : ℤ)| ≤
      ∑ j ∈ range (r / 2 + 1), ((p.choose j * q.choose (r - 2 * j) : ℕ) : ℤ) := by
  intro B' p q
  rcases exists_pair_embeddings hAU with ⟨a, b, haA, hbB, hab_ne, hR_card⟩
  let Act := (U.powersetCard r).filter fun f ↦ ∃ i : Fin p, (a i ∈ f ↔ b i ∉ f)
  let Inv := (U.powersetCard r).filter fun f ↦ ¬ ∃ i : Fin p, (a i ∈ f ↔ b i ∉ f)
  have hAct_split :
      #((U.powersetCard r).filter fun f ↦ Odd #(f ∩ A')) =
        #(Act.filter fun f ↦ Odd #(f ∩ A')) + #(Inv.filter fun f ↦ Odd #(f ∩ A')) := by
    have hpart := card_filter_add_card_filter_not
      (s := (U.powersetCard r).filter fun f ↦ Odd #(f ∩ A'))
      (fun f ↦ ∃ i : Fin p, (a i ∈ f ↔ b i ∉ f))
    have h1 : (((U.powersetCard r).filter fun f ↦ Odd #(f ∩ A')).filter
        fun f ↦ ∃ i : Fin p, (a i ∈ f ↔ b i ∉ f)) = Act.filter fun f ↦ Odd #(f ∩ A') := by
      ext f; simp only [Act, mem_filter]; exact and_right_comm
    have h2 : (((U.powersetCard r).filter fun f ↦ Odd #(f ∩ A')).filter
        fun f ↦ ¬ ∃ i : Fin p, (a i ∈ f ↔ b i ∉ f)) = Inv.filter fun f ↦ Odd #(f ∩ A') := by
      ext f; simp only [Inv, mem_filter]; exact and_right_comm
    rw [← hpart, h1, h2]
  have hAct_half : 2 * #(Act.filter fun f ↦ Odd #(f ∩ A')) = #Act :=
    pairSwap_active_half hAU a b haA hbB hab_ne
  have hInv_le : #Inv ≤ ∑ j ∈ range (r / 2 + 1), p.choose j * q.choose (r - 2 * j) :=
    pairSwap_inv_card_le a b hab_ne hR_card
  have hTotal : #(U.powersetCard r) = #Act + #Inv :=
    (card_filter_add_card_filter_not (s := U.powersetCard r) _).symm
  have hInv_odd_le : #(Inv.filter fun f ↦ Odd #(f ∩ A')) ≤ #Inv := card_filter_le _ _
  rw [card_powersetCard] at hTotal
  have h1 : (#Inv : ℤ) ≤
      ∑ j ∈ range (r / 2 + 1), ((p.choose j * q.choose (r - 2 * j) : ℕ) : ℤ) := by
    exact_mod_cast hInv_le
  rw [abs_le]
  constructor <;> omega

/-- Quantitative $d$-codegree bound for `parityBarrierHypergraph k n A`: for every `d`-subset `S`
(`d ≤ k`), $|2\,\deg_{H_0}(S) - \binom{n - d}{k - d}|$ is bounded by the pair-swapping binomial sum
on `U = univ \ S` and `A' = A \ S`. -/
theorem abs_two_mul_codegree_parityBarrierHypergraph_sub_le {d k n : ℕ} (hdk : d ≤ k)
    (A S : Finset (Fin n)) (hS : #S = d) :
    let U := (univ : Finset (Fin n)) \ S
    let A' := A \ S
    let B' := U \ A'
    let p := min #A' #B'
    let q := max #A' #B' - min #A' #B'
    |(2 * (parityBarrierHypergraph k n A).codegree S : ℤ) - (((n - d).choose (k - d) : ℕ) : ℤ)| ≤
      ∑ j ∈ range ((k - d) / 2 + 1), ((p.choose j * q.choose ((k - d) - 2 * j) : ℕ) : ℤ) := by
  intro U A' B' p q
  have hAU : A' ⊆ U := sdiff_subset_sdiff (subset_univ A) Subset.rfl
  have hU_card : #U = n - d := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin, hS]
  have hbase := abs_two_mul_odd_inter_sub_choose_le U A' (k - d) hAU
  rw [hU_card] at hbase
  let OddU := (U.powersetCard (k - d)).filter fun f ↦ Odd #(f ∩ A')
  let EvenU := (U.powersetCard (k - d)).filter fun f ↦ ¬ Odd #(f ∩ A')
  have hOE_sum : #OddU + #EvenU = (n - d).choose (k - d) := by
    have h := card_filter_add_card_filter_not (s := U.powersetCard (k - d)) (fun f ↦ Odd #(f ∩ A'))
    rwa [card_powersetCard, hU_card] at h
  have hcodeg : (parityBarrierHypergraph k n A).codegree S =
      if Odd #(S ∩ A) then #EvenU else #OddU := by
    rw [codegree_def]
    split_ifs with hSA
    · refine card_bij (fun e _ ↦ e \ S) ?_ ?_ ?_
      · intro e he
        rcases mem_filter.mp he with ⟨heH, hSe⟩
        rcases mem_filter.mp heH with ⟨hek, hodd⟩
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) Subset.rfl,
          by rw [card_sdiff_of_subset hSe, (mem_powersetCard.mp hek).2, hS]⟩, ?_⟩
        have hpart : e ∩ A = ((e \ S) ∩ A') ∪ (S ∩ A) := by
          ext x; simp only [mem_inter, mem_union, mem_sdiff, A']; tauto
        have hd : Disjoint ((e \ S) ∩ A') (S ∩ A) :=
          disjoint_sdiff_self_left.mono inter_subset_left inter_subset_left
        have hc : #(e ∩ A) = #((e \ S) ∩ A') + #(S ∩ A) := by
          rw [hpart, card_union_of_disjoint hd]
        rw [Nat.odd_iff] at hodd hSA ⊢; omega
      · intro e₁ he₁ e₂ he₂ hEq
        rw [← sdiff_union_of_subset (mem_filter.mp he₁).2,
          ← sdiff_union_of_subset (mem_filter.mp he₂).2, hEq]
      · intro f hf
        rcases mem_filter.mp hf with ⟨hfk, heven⟩
        rcases mem_powersetCard.mp hfk with ⟨hfU, hfc⟩
        have hdfS : Disjoint f S := disjoint_of_subset_left hfU sdiff_disjoint
        refine ⟨f ∪ S, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
          by rw [card_union_of_disjoint hdfS, hfc, hS]; omega⟩, ?_⟩, subset_union_right⟩,
          union_sdiff_cancel_right hdfS⟩
        have hpart : (f ∪ S) ∩ A = (f ∩ A') ∪ (S ∩ A) := by
          ext x
          simp only [mem_inter, mem_union, mem_sdiff, A']
          refine ⟨fun ⟨hx1, hxA⟩ ↦ hx1.elim
            (fun hxf ↦ Or.inl ⟨hxf, hxA, (mem_sdiff.mp (hfU hxf)).2⟩)
            (fun hxS ↦ Or.inr ⟨hxS, hxA⟩),
            fun h ↦ h.elim (fun ⟨hxf, hxA, _⟩ ↦ ⟨Or.inl hxf, hxA⟩)
              (fun ⟨hxS, hxA⟩ ↦ ⟨Or.inr hxS, hxA⟩)⟩
        have hd : Disjoint (f ∩ A') (S ∩ A) := hdfS.mono inter_subset_left inter_subset_left
        have hc : #((f ∪ S) ∩ A) = #(f ∩ A') + #(S ∩ A) := by
          rw [hpart, card_union_of_disjoint hd]
        rw [Nat.odd_iff] at hSA heven ⊢; omega
    · refine card_bij (fun e _ ↦ e \ S) ?_ ?_ ?_
      · intro e he
        rcases mem_filter.mp he with ⟨heH, hSe⟩
        rcases mem_filter.mp heH with ⟨hek, hodd⟩
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) Subset.rfl,
          by rw [card_sdiff_of_subset hSe, (mem_powersetCard.mp hek).2, hS]⟩, ?_⟩
        have hpart : e ∩ A = ((e \ S) ∩ A') ∪ (S ∩ A) := by
          ext x; simp only [mem_inter, mem_union, mem_sdiff, A']; tauto
        have hd : Disjoint ((e \ S) ∩ A') (S ∩ A) :=
          disjoint_sdiff_self_left.mono inter_subset_left inter_subset_left
        have hc : #(e ∩ A) = #((e \ S) ∩ A') + #(S ∩ A) := by
          rw [hpart, card_union_of_disjoint hd]
        rw [Nat.odd_iff] at hodd hSA ⊢; omega
      · intro e₁ he₁ e₂ he₂ hEq
        rw [← sdiff_union_of_subset (mem_filter.mp he₁).2,
          ← sdiff_union_of_subset (mem_filter.mp he₂).2, hEq]
      · intro f hf
        rcases mem_filter.mp hf with ⟨hfk, hodd_f⟩
        rcases mem_powersetCard.mp hfk with ⟨hfU, hfc⟩
        have hdfS : Disjoint f S := disjoint_of_subset_left hfU sdiff_disjoint
        refine ⟨f ∪ S, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
          by rw [card_union_of_disjoint hdfS, hfc, hS]; omega⟩, ?_⟩, subset_union_right⟩,
          union_sdiff_cancel_right hdfS⟩
        have hpart : (f ∪ S) ∩ A = (f ∩ A') ∪ (S ∩ A) := by
          ext x
          simp only [mem_inter, mem_union, mem_sdiff, A']
          refine ⟨fun ⟨hx1, hxA⟩ ↦ hx1.elim
            (fun hxf ↦ Or.inl ⟨hxf, hxA, (mem_sdiff.mp (hfU hxf)).2⟩)
            (fun hxS ↦ Or.inr ⟨hxS, hxA⟩),
            fun h ↦ h.elim (fun ⟨hxf, hxA, _⟩ ↦ ⟨Or.inl hxf, hxA⟩)
              (fun ⟨hxS, hxA⟩ ↦ ⟨Or.inr hxS, hxA⟩)⟩
        have hd : Disjoint (f ∩ A') (S ∩ A) := hdfS.mono inter_subset_left inter_subset_left
        have hc : #((f ∪ S) ∩ A) = #(f ∩ A') + #(S ∩ A) := by
          rw [hpart, card_union_of_disjoint hd]
        rw [Nat.odd_iff] at hSA hodd_f ⊢; omega
  rw [hcodeg]
  split_ifs
  · have hneg : (2 * (#EvenU : ℤ)) - (((n - d).choose (k - d) : ℕ) : ℤ) =
        - ((2 * (#OddU : ℤ)) - (((n - d).choose (k - d) : ℕ) : ℤ)) := by omega
    rw [hneg, abs_neg]
    exact hbase
  · exact hbase

end ParityInvolution

/-! ### 2. Exact Erdős–Gallai graph matching theorem ($k = 2$) -/

section ErdosGallai

private lemma choose_two_convex_step {a s n : ℕ} (ha : a ≤ s - 1) (hs1 : 1 ≤ s)
    (hsn : 2 * s ≤ n) :
    (n.choose 2 - (n - a).choose 2) + (2 * (s - 1 - a) + 1).choose 2 ≤
      max ((2 * s - 1).choose 2) (n.choose 2 - (n - s + 1).choose 2) := by
  let b := s - 1
  have hab : a ≤ b := ha
  have h2c : ∀ m : ℕ, (2 * (m.choose 2 : ℤ)) = (m : ℤ) * ((m : ℤ) - 1) := fun m ↦ by
    rcases m with _ | m
    · simp
    · have hm_even : 2 ∣ (m + 1) * m :=
        even_iff_two_dvd.mp (Nat.even_mul_pred_self (m + 1))
      have hnat : 2 * (m + 1).choose 2 = (m + 1) * m := by
        rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_div_cancel' hm_even]
      have hz : (2 * ((m + 1).choose 2 : ℤ)) = ((m : ℤ) + 1) * (m : ℤ) := by exact_mod_cast hnat
      rw [hz]; push_cast; ring
  have hsub_na : (n - a).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 (Nat.sub_le n a)
  have hsub_nb : (n - b).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 (Nat.sub_le n b)
  have hEq1 : 2 * s - 1 = 2 * b + 1 := by dsimp only [b]; omega
  have hEq2 : n - s + 1 = n - b := by dsimp only [b]; omega
  rw [hEq1, hEq2]
  change (n.choose 2 - (n - a).choose 2) + (2 * (b - a) + 1).choose 2 ≤
    max ((2 * b + 1).choose 2) (n.choose 2 - (n - b).choose 2)
  suffices h2le : 2 * (((n.choose 2 - (n - a).choose 2) + (2 * (b - a) + 1).choose 2 : ℕ) : ℤ) ≤
      2 * ((max ((2 * b + 1).choose 2) (n.choose 2 - (n - b).choose 2) : ℕ) : ℤ) by omega
  push_cast [Nat.cast_sub hsub_na, Nat.cast_sub hsub_nb, Nat.cast_max]
  rw [mul_add, mul_sub, mul_max_of_nonneg _ _ (by norm_num), mul_sub,
    h2c n, h2c (n - a), h2c (2 * (b - a) + 1), h2c (2 * b + 1), h2c (n - b)]
  push_cast [Nat.cast_sub (by omega : a ≤ n), Nat.cast_sub hab, Nat.cast_sub (by omega : b ≤ n)]
  by_cases ha0 : a = 0
  · subst ha0; apply le_trans _ (le_max_left _ _); ring_nf; exact le_rfl
  · by_cases hab_eq : a = b
    · subst hab_eq; apply le_trans _ (le_max_right _ _); ring_nf; exact le_rfl
    · have ha_pos : (0 : ℤ) < (a : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero ha0
      have hba_pos : (0 : ℤ) < (b : ℤ) - (a : ℤ) := by
        have : a < b := lt_of_le_of_ne hab hab_eq
        omega
      have hb_pos : (0 : ℤ) < (b : ℤ) := by linarith
      let L : ℤ := (n : ℤ) * ((n : ℤ) - 1) - ((n : ℤ) - (a : ℤ)) * ((n : ℤ) - (a : ℤ) - 1) +
        (2 * ((b : ℤ) - (a : ℤ)) + 1) * (2 * ((b : ℤ) - (a : ℤ)) + 1 - 1)
      let R1 : ℤ := (2 * (b : ℤ) + 1) * (2 * (b : ℤ) + 1 - 1)
      let R2 : ℤ := (n : ℤ) * ((n : ℤ) - 1) - ((n : ℤ) - (b : ℤ)) * ((n : ℤ) - (b : ℤ) - 1)
      have hid : (b : ℤ) * L = ((b : ℤ) - (a : ℤ)) * R1 + (a : ℤ) * R2 -
          3 * (b : ℤ) * (a : ℤ) * ((b : ℤ) - (a : ℤ)) := by
        dsimp only [L, R1, R2]; ring
      have hprod_pos : 0 ≤ 3 * (b : ℤ) * (a : ℤ) * ((b : ℤ) - (a : ℤ)) := by positivity
      have hmax_ge1 : R1 ≤ max R1 R2 := le_max_left _ _
      have hmax_ge2 : R2 ≤ max R1 R2 := le_max_right _ _
      have hcomb : ((b : ℤ) - (a : ℤ)) * R1 + (a : ℤ) * R2 ≤ (b : ℤ) * max R1 R2 := by
        calc ((b : ℤ) - (a : ℤ)) * R1 + (a : ℤ) * R2
            ≤ ((b : ℤ) - (a : ℤ)) * max R1 R2 + (a : ℤ) * max R1 R2 :=
              add_le_add (mul_le_mul_of_nonneg_left hmax_ge1 hba_pos.le)
                (mul_le_mul_of_nonneg_left hmax_ge2 ha_pos.le)
          _ = (b : ℤ) * max R1 R2 := by ring
      have hmul_le : (b : ℤ) * L ≤ (b : ℤ) * max R1 R2 := by linarith
      exact le_of_mul_le_mul_left hmul_le hb_pos

private lemma two_hypergraph_matchingNum_eq_maxMatchedOn {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 2 V) :
    let G : SimpleGraph V :=
      { Adj := fun u v ↦ u ≠ v ∧ ({u, v} : Finset V) ∈ H.edges
        symm := ⟨fun _ _ ⟨hne, he⟩ ↦ ⟨hne.symm, by rwa [pair_comm]⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
    2 * H.matchingNum = G.maxMatchedOn univ := by
  intro G
  apply le_antisymm
  · rcases H.exists_isMatching_card_eq_matchingNum with ⟨M, hM, hM_eq⟩
    have hex_partner : ∀ v ∈ matchingVerts M, ∃ w : V, v ≠ w ∧ ({v, w} : Finset V) ∈ M := by
      intro v hv
      rcases mem_matchingVerts_iff.mp hv with ⟨e, heM, hve⟩
      rcases card_eq_two.mp (H.edge_card e (hM.1 heM)) with ⟨a, b, hab, rfl⟩
      rcases mem_insert.mp hve with rfl | hvb
      · exact ⟨b, hab, heM⟩
      · rw [mem_singleton.mp hvb]; exact ⟨a, hab.symm, by rwa [pair_comm]⟩
    classical
    let m : V → Option V := fun v ↦
      if hv : v ∈ matchingVerts M then some (Classical.choose (hex_partner v hv)) else none
    have hm_uniq : ∀ {u w : V}, u ≠ w → ({u, w} : Finset V) ∈ M → m u = some w := by
      intro u w huw huwM
      have hu : u ∈ matchingVerts M :=
        mem_matchingVerts_iff.mpr ⟨{u, w}, huwM, mem_insert_self u {w}⟩
      have hspec := Classical.choose_spec (hex_partner u hu)
      set w' := Classical.choose (hex_partner u hu)
      have hm_eq : m u = some w' := dite_eq_left_of_eq_true (eq_true hu)
      rw [hm_eq]; congr 1
      by_contra hne_ww'
      have hne_edge : ({u, w'} : Finset V) ≠ ({u, w} : Finset V) := by
        intro hEq
        have hw_in : w ∈ ({u, w'} : Finset V) := hEq ▸ mem_insert_of_mem (mem_singleton_self w)
        rcases mem_insert.mp hw_in with rfl | hww'
        · exact huw rfl
        · exact hne_ww' (mem_singleton.mp hww').symm
      exact Finset.disjoint_left.mp (hM.2 hspec.2 huwM hne_edge)
        (mem_insert_self u {w'}) (mem_insert_self u {w})
    have hIsMatch : G.IsMatchOn univ m := by
      refine ⟨fun u w huw ↦ ?_, fun u w huw ↦ ?_⟩
      · by_cases hu : u ∈ matchingVerts M
        · have hm_eq : m u = some (Classical.choose (hex_partner u hu)) :=
            dite_eq_left_of_eq_true (eq_true hu)
          rw [hm_eq] at huw
          have hw := Option.some.inj huw
          rcases Classical.choose_spec (hex_partner u hu) with ⟨hne, hmem⟩
          rw [hw] at hne hmem
          exact ⟨mem_univ u, mem_univ w, hne, hM.1 hmem⟩
        · have hm_eq : m u = none := dite_eq_right_of_eq_false (eq_false hu)
          rw [hm_eq] at huw; cases huw
      · by_cases hu : u ∈ matchingVerts M
        · have hm_eq : m u = some (Classical.choose (hex_partner u hu)) :=
            dite_eq_left_of_eq_true (eq_true hu)
          rw [hm_eq] at huw
          have hw := Option.some.inj huw
          rcases Classical.choose_spec (hex_partner u hu) with ⟨hne, hmem⟩
          rw [hw] at hne hmem
          exact hm_uniq hne.symm (by rwa [pair_comm])
        · have hm_eq : m u = none := dite_eq_right_of_eq_false (eq_false hu)
          rw [hm_eq] at huw; cases huw
    have hmatched : SimpleGraph.matchedOn univ m = #(matchingVerts M) := by
      rw [SimpleGraph.matchedOn_def]
      congr 1; ext v
      simp only [mem_filter, mem_univ, true_and]
      by_cases hv : v ∈ matchingVerts M
      · have hm_eq : m v = some (Classical.choose (hex_partner v hv)) :=
          dite_eq_left_of_eq_true (eq_true hv)
        simp [hm_eq, hv]
      · have hm_eq : m v = none := dite_eq_right_of_eq_false (eq_false hv)
        simp [hm_eq, hv]
    rw [← hM_eq, mul_comm 2 #M, ← hM.card_matchingVerts, ← hmatched]
    exact SimpleGraph.matchedOn_le_maxMatchedOn hIsMatch
  · rcases G.exists_isMatchOn_maxMatchedOn univ with ⟨m, hm, hm_eq⟩
    let S_m : Finset V := univ.filter fun v ↦ (m v).isSome
    let edgeOf (v : V) : Finset V := match m v with | none => ∅ | some w => {v, w}
    let M_H : Finset (Finset V) := S_m.image edgeOf
    have hMH : H.IsMatching M_H := by
      refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
      · rcases mem_image.mp he with ⟨v, hv, rfl⟩
        rcases Option.isSome_iff_exists.mp (mem_filter.mp hv).2 with ⟨w, hmw⟩
        dsimp only [edgeOf]; rw [hmw]
        exact (hm.1 v w hmw).2.2.2
      · rcases mem_image.mp he₁ with ⟨v₁, hv₁, rfl⟩
        rcases mem_image.mp he₂ with ⟨v₂, hv₂, rfl⟩
        rcases Option.isSome_iff_exists.mp (mem_filter.mp hv₁).2 with ⟨w₁, hmw₁⟩
        rcases Option.isSome_iff_exists.mp (mem_filter.mp hv₂).2 with ⟨w₂, hmw₂⟩
        dsimp only [edgeOf] at hne
        rw [hmw₁, hmw₂] at hne
        change Disjoint (edgeOf v₁) (edgeOf v₂)
        dsimp only [edgeOf]
        rw [hmw₁, hmw₂, Finset.disjoint_left]
        intro x hx₁ hx₂
        have hmx₁ : edgeOf x = {v₁, w₁} := by
          rcases mem_insert.mp hx₁ with rfl | hxw₁
          · dsimp only [edgeOf]; rw [hmw₁]
          · rw [mem_singleton.mp hxw₁]; dsimp only [edgeOf]; rw [hm.2 v₁ w₁ hmw₁, pair_comm]
        have hmx₂ : edgeOf x = {v₂, w₂} := by
          rcases mem_insert.mp hx₂ with rfl | hxw₂
          · dsimp only [edgeOf]; rw [hmw₂]
          · rw [mem_singleton.mp hxw₂]; dsimp only [edgeOf]; rw [hm.2 v₂ w₂ hmw₂, pair_comm]
        exact hne (hmx₁.symm.trans hmx₂)
    have hcov : S_m ⊆ matchingVerts M_H := by
      intro v hv
      rcases Option.isSome_iff_exists.mp (mem_filter.mp hv).2 with ⟨w, hmw⟩
      refine mem_matchingVerts_iff.mpr ⟨edgeOf v, mem_image_of_mem edgeOf hv, ?_⟩
      dsimp only [edgeOf]; rw [hmw]; exact mem_insert_self v {w}
    rw [← hm_eq, SimpleGraph.matchedOn_def]
    calc #S_m ≤ #(matchingVerts M_H) := card_le_card hcov
      _ = 2 * #M_H := (mul_comm #M_H 2) ▸ hMH.card_matchingVerts
      _ ≤ 2 * H.matchingNum := Nat.mul_le_mul_left 2 hMH.card_le_matchingNum

private lemma odd_components_edges_le {V : Type*}
    (R : Finset V) (C : Finset (Finset V)) {t : ℕ}
    (hpos : ∀ K ∈ C, 1 ≤ #K) (hRC : #R + ∑ K ∈ C, (#K - 1) ≤ 2 * t) :
    #(R.powersetCard 2) + ∑ K ∈ C, #(K.powersetCard 2) ≤ (2 * t + 1).choose 2 := by
  have hchoose_add : ∀ x y : ℕ, x.choose 2 + y.choose 2 ≤ (x + y).choose 2 := fun x y ↦ by
    obtain ⟨a, ha⟩ := even_iff_two_dvd.mp (Nat.even_mul_pred_self x)
    obtain ⟨b, hb⟩ := even_iff_two_dvd.mp (Nat.even_mul_pred_self y)
    obtain ⟨c, hc⟩ := even_iff_two_dvd.mp (Nat.even_mul_pred_self (x + y))
    have hle : x * (x - 1) + y * (y - 1) ≤ (x + y) * (x + y - 1) := by
      rcases x with _ | x <;> rcases y with _ | y <;> simp
      nlinarith
    rw [Nat.choose_two_right, Nat.choose_two_right, Nat.choose_two_right, ha, hb, hc] at *
    simp only [Nat.mul_div_right _ (by omega : 0 < 2)]
    omega
  have hodd_pair : ∀ a b : ℕ, (a + 1).choose 2 + (b + 1).choose 2 ≤ (a + b + 1).choose 2 := by
    intro a b
    obtain ⟨u, hu⟩ := even_iff_two_dvd.mp (Nat.even_mul_pred_self (a + 1))
    obtain ⟨v, hv⟩ := even_iff_two_dvd.mp (Nat.even_mul_pred_self (b + 1))
    obtain ⟨w, hw⟩ := even_iff_two_dvd.mp (Nat.even_mul_pred_self (a + b + 1))
    have h1 : (a + 1) * a + (b + 1) * b ≤ (a + b + 1) * (a + b) := by nlinarith
    simp only [Nat.add_sub_cancel] at hu hv hw
    rw [Nat.choose_two_right, Nat.choose_two_right, Nat.choose_two_right]
    simp only [Nat.add_sub_cancel]
    rw [hu, hv, hw] at h1 ⊢
    simp only [Nat.mul_div_right _ (by omega : 0 < 2)]
    omega
  have hC_bound : ∀ S : Finset (Finset V), (∀ K ∈ S, 1 ≤ #K) →
      ∑ K ∈ S, (#K).choose 2 ≤ ((∑ K ∈ S, (#K - 1)) + 1).choose 2 := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert K S hKS ih =>
        intro hp
        rw [sum_insert hKS, sum_insert hKS]
        have hK1 : #K - 1 + 1 = #K := Nat.sub_add_cancel (hp K (mem_insert_self K S))
        have hih := ih (fun L hL ↦ hp L (mem_insert_of_mem hL))
        calc (#K).choose 2 + ∑ L ∈ S, (#L).choose 2
            ≤ (#K - 1 + 1).choose 2 + ((∑ L ∈ S, (#L - 1)) + 1).choose 2 := by
              rw [hK1]; exact Nat.add_le_add_left hih _
          _ ≤ ((#K - 1) + (∑ L ∈ S, (#L - 1)) + 1).choose 2 :=
              hodd_pair (#K - 1) (∑ L ∈ S, (#L - 1))
          _ = ((#K - 1 + ∑ L ∈ S, (#L - 1)) + 1).choose 2 := rfl
  simp only [card_powersetCard]
  calc (#R).choose 2 + ∑ K ∈ C, (#K).choose 2
      ≤ (#R).choose 2 + ((∑ K ∈ C, (#K - 1)) + 1).choose 2 :=
        Nat.add_le_add_left (hC_bound C hpos) _
    _ ≤ (#R + ((∑ K ∈ C, (#K - 1)) + 1)).choose 2 := hchoose_add _ _
    _ ≤ (2 * t + 1).choose 2 := Nat.choose_le_choose 2 (by omega)

/-- **Erdős–Gallai Theorem (1959)**: if `H` is a `2`-uniform hypergraph on `n` vertices (`1 ≤ s`,
`2 * s ≤ n`) with `H.matchingNum < s`, then
`#H.edges ≤ max ((2 * s - 1).choose 2) (n.choose 2 - (n - s + 1).choose 2)`. -/
theorem erdos_gallai_matching_bound {V : Type*} [Fintype V]
    (H : UniformHypergraph 2 V) {s : ℕ} (hs1 : 1 ≤ s) (hsn : 2 * s ≤ Fintype.card V)
    (hnu : H.matchingNum < s) :
    #H.edges ≤
      max ((2 * s - 1).choose 2)
        ((Fintype.card V).choose 2 - (Fintype.card V - s + 1).choose 2) := by
  classical
  let n := Fintype.card V
  let G : SimpleGraph V :=
    { Adj := fun u v ↦ u ≠ v ∧ ({u, v} : Finset V) ∈ H.edges
      symm := ⟨fun _ _ ⟨hne, he⟩ ↦ ⟨hne.symm, by rwa [pair_comm]⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
  have hG_match : 2 * H.matchingNum = G.maxMatchedOn univ :=
    two_hypergraph_matchingNum_eq_maxMatchedOn H
  obtain ⟨_, hTutte_raw⟩ := G.gallai_edmonds_structure univ
  obtain ⟨hbasic, hclosed, hdisjC, hD_eq⟩ := G.gallaiEdmondsComps_props univ
  let D := G.gallaiEdmondsD univ
  let A := G.gallaiEdmondsA univ
  let C := G.gallaiEdmondsComps univ
  let R : Finset V := univ \ (D ∪ A)
  have hdisjDA : Disjoint D A := G.disjoint_gallaiEdmondsD_gallaiEdmondsA univ
  have hcard_part : #D + #A + #R = n := by
    have hDA_sub : D ∪ A ⊆ univ := subset_univ _
    have h1 : #R = n - #(D ∪ A) := by
      dsimp only [R, n]; rw [card_sdiff_of_subset hDA_sub, card_univ]
    have h2 : #(D ∪ A) ≤ n := by dsimp only [n]; rw [← card_univ]; exact card_le_card hDA_sub
    rw [card_union_of_disjoint hdisjDA] at h1 h2
    omega
  have hTutte : n + #A = G.maxMatchedOn univ + #C := by
    dsimp only [n, A, C]; rwa [card_univ] at hTutte_raw
  have hmax_le : G.maxMatchedOn univ ≤ 2 * (s - 1) := by omega
  have hD_card : #D = ∑ K ∈ C, #K := by
    change #D = ∑ K ∈ C, #(id K)
    rw [← card_biUnion hdisjC, hD_eq]
  have hC_le_D : #C ≤ #D := by
    rw [hD_card, card_eq_sum_ones]
    exact sum_le_sum fun K hK ↦ card_pos.mpr (hbasic K hK).1
  have ha_le : #A ≤ s - 1 := by omega
  have hedge_decomp : H.edges ⊆
      (((univ : Finset V).powersetCard 2 \ ((univ \ A).powersetCard 2)) ∪ R.powersetCard 2) ∪
        C.biUnion (fun K ↦ K.powersetCard 2) := by
    intro e he
    have he2 := H.edge_card e he
    rcases card_eq_two.mp he2 with ⟨u, v, huv, rfl⟩
    have hadj : G.Adj u v := ⟨huv, he⟩
    by_cases hA_hit : ¬ ({u, v} : Finset V) ⊆ univ \ A
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr
        ⟨mem_powersetCard.mpr ⟨subset_univ _, he2⟩,
          fun hp ↦ hA_hit (mem_powersetCard.mp hp).1⟩))
    · push Not at hA_hit
      have huA : u ∉ A := (mem_sdiff.mp (hA_hit (mem_insert_self u {v}))).2
      have hvA : v ∉ A := (mem_sdiff.mp (hA_hit (mem_insert_of_mem (mem_singleton_self v)))).2
      by_cases huD : u ∈ D
      · have hvD : v ∈ D := by
          by_contra hnvD
          exact hvA (SimpleGraph.mem_gallaiEdmondsA.mpr ⟨mem_univ v, hnvD, u, huD, hadj⟩)
        have huD' : u ∈ C.biUnion id := by rwa [hD_eq]
        rcases mem_biUnion.mp huD' with ⟨K, hK, huK⟩
        have hvK : v ∈ K := hclosed K hK u huK v hvD hadj
        exact mem_union_right _ (mem_biUnion.mpr ⟨K, hK, mem_powersetCard.mpr
          ⟨fun x hx ↦ (mem_insert.mp hx).elim (fun h ↦ h ▸ huK)
            (fun h ↦ (mem_singleton.mp h) ▸ hvK), he2⟩⟩)
      · have hvD : v ∉ D := fun hvD ↦
          huA (SimpleGraph.mem_gallaiEdmondsA.mpr ⟨mem_univ u, huD, v, hvD, hadj.symm⟩)
        have huR : u ∈ R := mem_sdiff.mpr ⟨mem_univ u, fun h ↦ (mem_union.mp h).elim huD huA⟩
        have hvR : v ∈ R := mem_sdiff.mpr ⟨mem_univ v, fun h ↦ (mem_union.mp h).elim hvD hvA⟩
        exact mem_union_left _ (mem_union_right _ (mem_powersetCard.mpr
          ⟨fun x hx ↦ (mem_insert.mp hx).elim (fun h ↦ h ▸ huR)
            (fun h ↦ (mem_singleton.mp h) ▸ hvR), he2⟩))
  have hRC_le : #R + ∑ K ∈ C, (#K - 1) ≤ 2 * (s - 1 - #A) := by
    have h1 : ∀ K ∈ C, #K - 1 + 1 = #K := fun K hK ↦
      Nat.sub_add_cancel (card_pos.mpr (hbasic K hK).1)
    have h2 : (∑ K ∈ C, (#K - 1)) + #C = ∑ K ∈ C, #K := by
      rw [card_eq_sum_ones (s := C), ← sum_add_distrib, sum_congr rfl h1]
    omega
  have hRC_edges := odd_components_edges_le R C
    (fun K hK ↦ card_pos.mpr (hbasic K hK).1) hRC_le
  have hA_edges : #((univ : Finset V).powersetCard 2 \ ((univ \ A).powersetCard 2)) =
      n.choose 2 - (n - #A).choose 2 := by
    rw [card_sdiff_of_subset (powersetCard_mono sdiff_subset), card_powersetCard,
      card_powersetCard, card_univ, card_sdiff_of_subset (subset_univ A), card_univ]
  calc #H.edges
      ≤ #((((univ : Finset V).powersetCard 2 \ ((univ \ A).powersetCard 2)) ∪ R.powersetCard 2) ∪
          C.biUnion (fun K ↦ K.powersetCard 2)) := card_le_card hedge_decomp
    _ ≤ #((univ : Finset V).powersetCard 2 \ ((univ \ A).powersetCard 2)) +
          #(R.powersetCard 2) + ∑ K ∈ C, #(K.powersetCard 2) := by
        have h1 := card_union_le
          (((univ : Finset V).powersetCard 2 \ ((univ \ A).powersetCard 2)) ∪ R.powersetCard 2)
          (C.biUnion fun K ↦ K.powersetCard 2)
        have h2 := card_union_le
          ((univ : Finset V).powersetCard 2 \ ((univ \ A).powersetCard 2)) (R.powersetCard 2)
        have h3 : #(C.biUnion fun K ↦ K.powersetCard 2) ≤ ∑ K ∈ C, #(K.powersetCard 2) :=
          card_biUnion_le
        omega
    _ ≤ (n.choose 2 - (n - #A).choose 2) + (2 * (s - 1 - #A) + 1).choose 2 := by
        rw [hA_edges]; omega
    _ ≤ max ((2 * s - 1).choose 2) (n.choose 2 - (n - s + 1).choose 2) :=
        choose_two_convex_step ha_le hs1 hsn

/-- **Exact Erdős–Gallai Threshold Formula ($k = 2$)**: for `1 ≤ s ≤ n / 2`,
$m_0^s(2, n) = \max\left\{\binom{2s - 1}{2}, \binom{n}{2} - \binom{n - s + 1}{2}\right\} + 1$. -/
theorem integralDiracThreshold_zero_two_eq {n s : ℕ} (hs1 : 1 ≤ s) (hsn : 2 * s ≤ n) :
    integralDiracThreshold 0 2 n s =
      max ((2 * s - 1).choose 2) (n.choose 2 - (n - s + 1).choose 2) + 1 := by
  apply le_antisymm
  · refine integralDiracThreshold_le_of_forall fun H hle ↦ ?_
    rw [minDDegree_zero] at hle
    by_contra hlt
    push Not at hlt
    have hEG := erdos_gallai_matching_bound H hs1 (by simpa [Fintype.card_fin] using hsn) hlt
    rw [Fintype.card_fin] at hEG
    omega
  · have h1 : (2 * s - 1).choose 2 + 1 ≤ integralDiracThreshold 0 2 n s := by
      let Hc := cliqueBarrierHypergraph 2 n (2 * s - 1)
      have hlt : Hc.matchingNum < s := by
        have hle := Hc.matchingNum_le_fracMatchingNum.trans
          (fracMatchingNum_cliqueBarrierHypergraph_le (by omega) (by omega))
        have hlt_r : ((2 * s - 1 : ℕ) : ℝ) / 2 < (s : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * s), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
          linarith
        exact_mod_cast hle.trans_lt hlt_r
      have hlb := succ_minDDegree_le_integralDiracThreshold (d := 0) hlt
      rw [minDDegree_zero, card_edges_cliqueBarrierHypergraph (by omega)] at hlb
      exact hlb
    have h2 : (n.choose 2 - (n - s + 1).choose 2) + 1 ≤ integralDiracThreshold 0 2 n s := by
      let Hs := spaceBarrierHypergraph 2 n (s - 1)
      have hlt : Hs.matchingNum < s := by
        have hle := Hs.matchingNum_le_fracMatchingNum.trans
          (fracMatchingNum_spaceBarrierHypergraph_le (by omega) (by omega))
        have hnat : Hs.matchingNum ≤ s - 1 := by exact_mod_cast hle
        omega
      have hlb := succ_minDDegree_le_integralDiracThreshold (d := 0) hlt
      dsimp only [Hs] at hlb
      have hdeg := minDDegree_spaceBarrierHypergraph (d := 0) (k := 2) (n := n) (t := s - 1)
        (by omega) (by omega)
      have hsub : n - (s - 1) = n - s + 1 := by omega
      rw [hdeg, Nat.sub_zero, Nat.sub_zero, hsub] at hlb
      exact hlb
    omega

/-- Unconditional verification of `ErdosMatchingConjectureFor` at `k = 2` (Erdős–Gallai 1959). -/
theorem erdosMatchingConjectureFor_two {n s : ℕ} (hs1 : 1 ≤ s) (hsn : 2 * s ≤ n) :
    ErdosMatchingConjectureFor 2 n s :=
  integralDiracThreshold_zero_two_eq hs1 hsn

end ErdosGallai

end TauCeti.UniformHypergraph
