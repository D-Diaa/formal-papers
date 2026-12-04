module

public import PaperLib.Combinatorics.Additive.BipartiteGridNorm

import PaperLib.Combinatorics.Additive.SoftRectangles

/-!
# Bipartite Grid-Norm Sifting and Spread Kernels

This module proves the non-strict and strict bipartite grid-norm sifting lemmas extracting dense
combinatorial rectangles with elevated average from kernels satisfying
`(1 + ε) * bipartiteAvg A ≤ gridNorm l k A`, defines `(r, ε)`-spread bipartite kernels
`Finset.IsBipartiteSpread`, and deduces the upper bound `gridNorm l k A ≤ (1 + 2 * ε) *
bipartiteAvg A` for spread kernels.

## Main declarations

* `Finset.exists_rect_avg_ge_of_gridNorm_ge`, `Finset.exists_rect_avg_gt_of_gridNorm_gt`:
  non-strict and strict bipartite grid-norm sifting lemmas.
* `Finset.IsBipartiteSpread`, `Finset.isBipartiteSpread_def`, `Finset.isBipartiteSpread_iff`:
  `(r, ε)`-spreadness predicate for bipartite kernels `A : X → Y → ℝ`.
* `Finset.gridNorm_le_of_spread`: grid-norm bound for `(r, ε)`-spread `[0, 1]`-valued kernels.
-/

public section

open scoped BigOperators

namespace Finset

section GridNormSifting

variable {X Y : Type*} [Fintype X] [Fintype Y]

private lemma prod_prefix_telescope {m : ℕ} (M : ℕ → ℝ) :
    M 0 * ∏ r : Fin m, M (r.1 + 1) = M m * ∏ r : Fin m, M r.1 := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    calc
      M 0 * ((∏ i : Fin m, M (i.1 + 1)) * M (m + 1))
        = (M 0 * ∏ i : Fin m, M (i.1 + 1)) * M (m + 1) := by ring
      _ = (M m * ∏ i : Fin m, M i.1) * M (m + 1) := by rw [ih]
      _ = M (m + 1) * ((∏ i : Fin m, M i.1) * M m) := by ring

private lemma exists_sifting_rect_aux {A : X → Y → ℝ} {l k : ℕ} {δ ε : ℝ}
    (hA₀ : ∀ x y, 0 ≤ A x y) (hA₁ : ∀ x y, A x y ≤ 1)
    (hδ : 0 < δ) (hμ : δ ≤ bipartiteAvg A) (hl : 0 < l) (hk : 0 < k) (hε : 0 < ε)
    (hnorm : (1 + ε) * bipartiteAvg A ≤ gridNorm l k A) :
    ∃ (X' : Finset X) (Y' : Finset Y),
      X'.Nonempty ∧ Y'.Nonempty ∧
      ε * δ ^ (l * k + 1) / 2 ≤
        ((#X' : ℝ) * (#Y' : ℝ)) / ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ∧
      (1 + ε / 2) * bipartiteAvg A ≤ ((#X' : ℝ) * (#Y' : ℝ))⁻¹ * ∑ x ∈ X', ∑ y ∈ Y', A x y := by
  classical
  let μ : ℝ := bipartiteAvg A
  have hμ_pos : 0 < μ := hδ.trans_le hμ
  have hX_ne : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : μ = 0 := by simp [μ, bipartiteAvg_def]
    linarith
  have hY_ne : Nonempty Y := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : μ = 0 := by simp [μ, bipartiteAvg_def]
    linarith
  have hX_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hY_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let m : ℕ := l * k
  have hm_pos : 0 < m := Nat.mul_pos hl hk
  have hmom_ge : ((1 + ε) * μ) ^ m ≤ gridMoment l k A := by
    rw [← gridNorm_pow_of_nonneg hl hk hA₀]
    exact pow_le_pow_left₀ (by positivity) hnorm m
  let e : Fin l × Fin k ≃ Fin m := finProdFinEquiv
  let u : (Fin l → X) → (Fin k → Y) → Fin m → ℝ :=
    fun x y q ↦ A (x (e.symm q).1) (y (e.symm q).2)
  have hu₀ : ∀ x y q, 0 ≤ u x y q := fun x y q ↦ hA₀ _ _
  have hu₁ : ∀ x y q, u x y q ≤ 1 := fun x y q ↦ hA₁ _ _
  let wNorm : ℝ := (Fintype.card X : ℝ)⁻¹ ^ l * (Fintype.card Y : ℝ)⁻¹ ^ k
  have hwNorm_pos : 0 < wNorm := by positivity
  have hprod_eq : gridMoment l k A =
      wNorm * ∑ x : Fin l → X, ∑ y : Fin k → Y, ∏ q : Fin m, u x y q := by
    rw [gridMoment_eq_avg_prod]
    congr 1
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    rw [← Fintype.prod_prod_type' (fun i j ↦ A (x i) (y j))]
    exact Fintype.prod_equiv e (fun p : Fin l × Fin k ↦ A (x p.1) (y p.2)) (u x y) fun p ↦ by
      simp [u]
  have h1_eq : (1 : ℝ) = wNorm * ∑ _x : Fin l → X, ∑ _y : Fin k → Y, (1 : ℝ) := by
    dsimp [wNorm]
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_pow]
    have hX1 : ((Fintype.card X : ℝ)⁻¹ * (Fintype.card X : ℝ)) ^ l = 1 := by
      rw [inv_mul_cancel₀ hX_pos.ne', one_pow]
    have hY1 : ((Fintype.card Y : ℝ)⁻¹ * (Fintype.card Y : ℝ)) ^ k = 1 := by
      rw [inv_mul_cancel₀ hY_pos.ne', one_pow]
    calc
      (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ = ((Fintype.card X : ℝ)⁻¹ * (Fintype.card X : ℝ)) ^ l *
            ((Fintype.card Y : ℝ)⁻¹ * (Fintype.card Y : ℝ)) ^ k := by rw [hX1, hY1]
      _ = (Fintype.card X : ℝ)⁻¹ ^ l * (Fintype.card Y : ℝ)⁻¹ ^ k *
            ((Fintype.card X : ℝ) ^ l * (Fintype.card Y : ℝ) ^ k) := by
          rw [mul_pow, mul_pow]
          ring
  let M_seq : ℕ → ℝ := fun t ↦
    wNorm * ∑ x : Fin l → X, ∑ y : Fin k → Y,
      ∏ q ∈ univ.filter (fun q : Fin m ↦ q.1 < t), u x y q
  have hM0 : M_seq 0 = 1 := by
    have hfilt : (univ.filter fun q : Fin m ↦ q.1 < 0) = ∅ := by
      ext q; simp
    dsimp [M_seq]
    rw [hfilt]
    simp only [prod_empty]
    exact h1_eq.symm
  have hMm : M_seq m = gridMoment l k A := by
    have hfilt : (univ.filter fun q : Fin m ↦ q.1 < m) = univ := by
      ext q; simp
    dsimp [M_seq]
    rw [hfilt, hprod_eq]
  have hM_ge_mom : ∀ t : ℕ, gridMoment l k A ≤ M_seq t := by
    intro t
    rw [hprod_eq]
    dsimp [M_seq]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ ?_)
      hwNorm_pos.le
    have hsub : univ.filter (fun q : Fin m ↦ q.1 < t) ⊆ univ := subset_univ _
    rw [← prod_sdiff hsub]
    exact mul_le_of_le_one_left (prod_nonneg fun q _ ↦ hu₀ x y q)
      ((Finset.prod_le_prod₀ (fun q _ ↦ hu₀ x y q) (fun q _ ↦ hu₁ x y q)).trans_eq
        prod_const_one)
  have hmom_pos : 0 < gridMoment l k A :=
    (pow_pos (by positivity : 0 < (1 + ε) * μ) m).trans_le hmom_ge
  have hM_pos : ∀ t : ℕ, 0 < M_seq t := fun t ↦ hmom_pos.trans_le (hM_ge_mom t)
  have hex_r : ∃ r : Fin m, (1 + ε) * μ * M_seq r.1 ≤ M_seq (r.1 + 1) := by
    by_contra hall
    push Not at hall
    have h_ne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, mem_univ _⟩
    have hprod_lt :
        ∏ r : Fin m, M_seq (r.1 + 1) < ∏ r : Fin m, ((1 + ε) * μ * M_seq r.1) :=
      Finset.prod_lt_prod_of_nonempty₀ (fun r _ ↦ hM_pos (r.1 + 1)) (fun r _ ↦ hall r) h_ne
    have hprod_rhs :
        ∏ r : Fin m, ((1 + ε) * μ * M_seq r.1) =
          ((1 + ε) * μ) ^ m * ∏ r : Fin m, M_seq r.1 := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    have hprod_lhs_pos : 0 < ∏ r : Fin m, M_seq r.1 :=
      prod_pos fun r _ ↦ hM_pos r.1
    have hprod_le :
        ((1 + ε) * μ) ^ m * ∏ r : Fin m, M_seq r.1 ≤ M_seq m * ∏ r : Fin m, M_seq r.1 :=
      mul_le_mul_of_nonneg_right (hmom_ge.trans_eq hMm.symm) hprod_lhs_pos.le
    have htel_prod := prod_prefix_telescope (m := m) M_seq
    rw [hM0, one_mul] at htel_prod
    linarith [hprod_lt, hprod_rhs, hprod_le, htel_prod]
  obtain ⟨r, hr_bound⟩ := hex_r
  let i₀ : Fin l := (e.symm r).1
  let j₀ : Fin k := (e.symm r).2
  let X'Type := {i : Fin l // i ≠ i₀} → X
  let Y'Type := {j : Fin k // j ≠ j₀} → Y
  let splitX : (Fin l → X) ≃ X × X'Type := Equiv.piSplitAt i₀ (fun _ ↦ X)
  let splitY : (Fin k → Y) ≃ Y × Y'Type := Equiv.piSplitAt j₀ (fun _ ↦ Y)
  let Q_prev : Finset (Fin m) := univ.filter (fun q : Fin m ↦ q.1 < r.1)
  have hr_notMem : r ∉ Q_prev := by simp [Q_prev]
  have hij_ne : ∀ q ∈ Q_prev, (e.symm q).1 ≠ i₀ ∨ (e.symm q).2 ≠ j₀ := by
    intro q hq
    by_contra hboth
    push Not at hboth
    exact hr_notMem (e.symm.injective (Prod.ext hboth.1 hboth.2) ▸ hq)
  let Q_const : Finset (Fin m) := Q_prev.filter (fun q ↦ (e.symm q).1 ≠ i₀ ∧ (e.symm q).2 ≠ j₀)
  let Q_row : Finset (Fin m) := Q_prev.filter (fun q ↦ (e.symm q).1 = i₀)
  let Q_col : Finset (Fin m) := Q_prev.filter (fun q ↦ (e.symm q).1 ≠ i₀ ∧ (e.symm q).2 = j₀)
  have hQ_part : Q_prev = Q_row ∪ (Q_col ∪ Q_const) := by
    ext q
    simp only [Q_row, Q_col, Q_const, mem_union, mem_filter]
    tauto
  have hQ_disj1 : Disjoint Q_row (Q_col ∪ Q_const) := by
    rw [disjoint_left]
    intro q h1 h2
    simp only [Q_row, Q_col, Q_const, mem_union, mem_filter] at h1 h2
    rcases h2 with h2 | h2 <;> exact h2.2.1 h1.2
  have hQ_disj2 : Disjoint Q_col Q_const := by
    rw [disjoint_left]
    intro q h1 h2
    exact (mem_filter.mp h2).2.2 (mem_filter.mp h1).2.2
  let C_val : X'Type → Y'Type → ℝ := fun x' y' ↦
    ∏ q ∈ Q_const,
      if h : (e.symm q).1 ≠ i₀ ∧ (e.symm q).2 ≠ j₀ then
        A (x' ⟨(e.symm q).1, h.1⟩) (y' ⟨(e.symm q).2, h.2⟩)
      else 1
  let a_val : Y'Type → X → ℝ := fun y' u₀ ↦
    ∏ q ∈ Q_row, if h2 : (e.symm q).2 ≠ j₀ then A u₀ (y' ⟨(e.symm q).2, h2⟩) else 1
  let b_val : X'Type → Y → ℝ := fun x' v₀ ↦
    ∏ q ∈ Q_col, if h1 : (e.symm q).1 ≠ i₀ then A (x' ⟨(e.symm q).1, h1⟩) v₀ else 1
  have hC₀ : ∀ x' y', 0 ≤ C_val x' y' := fun x' y' ↦ prod_nonneg fun q _ ↦ by
    split_ifs
    · exact hA₀ _ _
    · exact zero_le_one
  have hC₁ : ∀ x' y', C_val x' y' ≤ 1 := fun x' y' ↦
    (Finset.prod_le_prod₀ (fun q _ ↦ by split_ifs; exacts [hA₀ _ _, zero_le_one])
      (fun q _ ↦ by split_ifs; exacts [hA₁ _ _, le_rfl])).trans_eq prod_const_one
  have ha₀_val : ∀ y' u₀, 0 ≤ a_val y' u₀ := fun y' u₀ ↦ prod_nonneg fun q _ ↦ by
    split_ifs
    · exact hA₀ _ _
    · exact zero_le_one
  have ha₁_val : ∀ y' u₀, a_val y' u₀ ≤ 1 := fun y' u₀ ↦
    (Finset.prod_le_prod₀ (fun q _ ↦ by split_ifs; exacts [hA₀ _ _, zero_le_one])
      (fun q _ ↦ by split_ifs; exacts [hA₁ _ _, le_rfl])).trans_eq prod_const_one
  have hb₀_val : ∀ x' v₀, 0 ≤ b_val x' v₀ := fun x' v₀ ↦ prod_nonneg fun q _ ↦ by
    split_ifs
    · exact hA₀ _ _
    · exact zero_le_one
  have hb₁_val : ∀ x' v₀, b_val x' v₀ ≤ 1 := fun x' v₀ ↦
    (Finset.prod_le_prod₀ (fun q _ ↦ by split_ifs; exacts [hA₀ _ _, zero_le_one])
      (fun q _ ↦ by split_ifs; exacts [hA₁ _ _, le_rfl])).trans_eq prod_const_one
  have hfactor_prod : ∀ (u₀ : X) (x' : X'Type) (v₀ : Y) (y' : Y'Type),
      (∏ q ∈ Q_prev, u (splitX.symm (u₀, x')) (splitY.symm (v₀, y')) q) =
        C_val x' y' * (a_val y' u₀ * b_val x' v₀) := by
    intro u₀ x' v₀ y'
    rw [hQ_part, prod_union hQ_disj1, prod_union hQ_disj2]
    have hrow :
        (∏ q ∈ Q_row, u (splitX.symm (u₀, x')) (splitY.symm (v₀, y')) q) = a_val y' u₀ := by
      refine prod_congr rfl fun q hq ↦ ?_
      have hq_i : (e.symm q).1 = i₀ := (mem_filter.mp hq).2
      have hq_j : (e.symm q).2 ≠ j₀ := by
        rcases hij_ne q (mem_filter.mp hq).1 with h | h
        · exact absurd hq_i h
        · exact h
      dsimp [u, a_val]
      simp only [hq_j, not_false_eq_true, ↓reduceDIte]
      have hx_eq : splitX.symm (u₀, x') (e.symm q).1 = u₀ := by
        rw [hq_i]
        dsimp [splitX]
        rw [Equiv.piSplitAt_symm_apply]
        simp
      have hy_eq : splitY.symm (v₀, y') (e.symm q).2 = y' ⟨(e.symm q).2, hq_j⟩ := by
        dsimp [splitY]
        rw [Equiv.piSplitAt_symm_apply]
        simp [hq_j]
      rw [hx_eq, hy_eq]
    have hcol :
        (∏ q ∈ Q_col, u (splitX.symm (u₀, x')) (splitY.symm (v₀, y')) q) = b_val x' v₀ := by
      refine prod_congr rfl fun q hq ↦ ?_
      have hq_i : (e.symm q).1 ≠ i₀ := (mem_filter.mp hq).2.1
      have hq_j : (e.symm q).2 = j₀ := (mem_filter.mp hq).2.2
      dsimp [u, b_val]
      simp only [hq_i, not_false_eq_true, ↓reduceDIte]
      have hx_eq : splitX.symm (u₀, x') (e.symm q).1 = x' ⟨(e.symm q).1, hq_i⟩ := by
        dsimp [splitX]
        rw [Equiv.piSplitAt_symm_apply]
        simp [hq_i]
      have hy_eq : splitY.symm (v₀, y') (e.symm q).2 = v₀ := by
        rw [hq_j]
        dsimp [splitY]
        rw [Equiv.piSplitAt_symm_apply]
        simp
      rw [hx_eq, hy_eq]
    have hconst :
        (∏ q ∈ Q_const, u (splitX.symm (u₀, x')) (splitY.symm (v₀, y')) q) = C_val x' y' := by
      refine prod_congr rfl fun q hq ↦ ?_
      have hq_ij : (e.symm q).1 ≠ i₀ ∧ (e.symm q).2 ≠ j₀ := (mem_filter.mp hq).2
      dsimp [u, C_val]
      simp only [hq_ij.1, hq_ij.2, not_false_eq_true, and_self, ↓reduceDIte]
      have hx_eq : splitX.symm (u₀, x') (e.symm q).1 = x' ⟨(e.symm q).1, hq_ij.1⟩ := by
        dsimp [splitX]
        rw [Equiv.piSplitAt_symm_apply]
        simp [hq_ij.1]
      have hy_eq : splitY.symm (v₀, y') (e.symm q).2 = y' ⟨(e.symm q).2, hq_ij.2⟩ := by
        dsimp [splitY]
        rw [Equiv.piSplitAt_symm_apply]
        simp [hq_ij.2]
      rw [hx_eq, hy_eq]
    rw [hrow, hcol, hconst]
    ring
  have hur_eq : ∀ (u₀ : X) (x' : X'Type) (v₀ : Y) (y' : Y'Type),
      u (splitX.symm (u₀, x')) (splitY.symm (v₀, y')) r = A u₀ v₀ := by
    intro u₀ x' v₀ y'
    change A (splitX.symm (u₀, x') i₀) (splitY.symm (v₀, y') j₀) = A u₀ v₀
    dsimp [splitX, splitY]
    rw [Equiv.piSplitAt_symm_apply, Equiv.piSplitAt_symm_apply]
    simp
  let wPrime : ℝ := (Fintype.card X : ℝ)⁻¹ ^ (l - 1) * (Fintype.card Y : ℝ)⁻¹ ^ (k - 1)
  have hwPrime_pos : 0 < wPrime := by positivity
  have hwNorm_split : wNorm = wPrime * ((Fintype.card X : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹) := by
    dsimp [wNorm, wPrime]
    have hl_pow : (Fintype.card X : ℝ)⁻¹ ^ l =
        (Fintype.card X : ℝ)⁻¹ ^ (l - 1) * (Fintype.card X : ℝ)⁻¹ := by
      conv_lhs => rw [← Nat.sub_add_cancel hl, pow_succ]
    have hk_pow : (Fintype.card Y : ℝ)⁻¹ ^ k =
        (Fintype.card Y : ℝ)⁻¹ ^ (k - 1) * (Fintype.card Y : ℝ)⁻¹ := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
    rw [hl_pow, hk_pow]; ring
  let M_r : ℝ := wPrime * ∑ x' : X'Type, ∑ y' : Y'Type,
    C_val x' y' * bipartiteAvg (fun u₀ v₀ ↦ a_val y' u₀ * b_val x' v₀)
  let M_r1 : ℝ := wPrime * ∑ x' : X'Type, ∑ y' : Y'Type,
    C_val x' y' * bipartiteAvg (fun u₀ v₀ ↦ (a_val y' u₀ * b_val x' v₀) * A u₀ v₀)
  have hM_seq_r : M_seq r.1 = M_r := by
    dsimp [M_seq, M_r]
    rw [hwNorm_split, mul_assoc wPrime]
    congr 1
    rw [← Fintype.sum_equiv splitX.symm
      (fun p : X × X'Type ↦ ∑ y : Fin k → Y, ∏ q ∈ Q_prev, u (splitX.symm p) y q)
      (fun x : Fin l → X ↦ ∑ y : Fin k → Y, ∏ q ∈ Q_prev, u x y q) (fun _ ↦ rfl)]
    have hinner : ∀ p : X × X'Type,
        (∑ y : Fin k → Y, ∏ q ∈ Q_prev, u (splitX.symm p) y q) =
          ∑ q : Y × Y'Type, ∏ q' ∈ Q_prev, u (splitX.symm p) (splitY.symm q) q' :=
      fun p ↦ (Fintype.sum_equiv splitY.symm _ _ (fun _ ↦ rfl)).symm
    simp_rw [hinner, Fintype.sum_prod_type, hfactor_prod]
    have hswap :
        (∑ u₀ : X, ∑ x' : X'Type, ∑ v₀ : Y, ∑ y' : Y'Type,
          C_val x' y' * (a_val y' u₀ * b_val x' v₀)) =
        ∑ x' : X'Type, ∑ y' : Y'Type,
          C_val x' y' * ∑ u₀ : X, ∑ v₀ : Y, a_val y' u₀ * b_val x' v₀ := by
      have h1 : ∀ u₀ : X,
          (∑ x' : X'Type, ∑ v₀ : Y, ∑ y' : Y'Type,
            C_val x' y' * (a_val y' u₀ * b_val x' v₀)) =
          ∑ x' : X'Type, ∑ y' : Y'Type,
            C_val x' y' * ∑ v₀ : Y, a_val y' u₀ * b_val x' v₀ := by
        intro u₀
        refine sum_congr rfl fun x' _ ↦ ?_
        rw [sum_comm]
        refine sum_congr rfl fun y' _ ↦ ?_
        rw [← mul_sum]
      simp_rw [h1]
      rw [sum_comm]
      refine sum_congr rfl fun x' _ ↦ ?_
      rw [sum_comm]
      refine sum_congr rfl fun y' _ ↦ ?_
      rw [← mul_sum]
    rw [hswap]
    simp_rw [bipartiteAvg_def]
    rw [mul_sum]
    refine sum_congr rfl fun x' _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun y' _ ↦ by ring
  have hM_seq_r1 : M_seq (r.1 + 1) = M_r1 := by
    have hQ_succ : univ.filter (fun q : Fin m ↦ q.1 < r.1 + 1) = insert r Q_prev := by
      ext q
      simp only [Q_prev, mem_insert, mem_filter, mem_univ, true_and, Fin.ext_iff]
      omega
    dsimp [M_seq, M_r1]
    simp_rw [hQ_succ, prod_insert hr_notMem]
    rw [hwNorm_split, mul_assoc wPrime]
    congr 1
    rw [← Fintype.sum_equiv splitX.symm
      (fun p : X × X'Type ↦
        ∑ y : Fin k → Y, u (splitX.symm p) y r * ∏ q ∈ Q_prev, u (splitX.symm p) y q)
      (fun x : Fin l → X ↦ ∑ y : Fin k → Y, u x y r * ∏ q ∈ Q_prev, u x y q) (fun _ ↦ rfl)]
    have hinner : ∀ p : X × X'Type,
        (∑ y : Fin k → Y, u (splitX.symm p) y r * ∏ q ∈ Q_prev, u (splitX.symm p) y q) =
          ∑ q : Y × Y'Type,
            u (splitX.symm p) (splitY.symm q) r *
              ∏ q' ∈ Q_prev, u (splitX.symm p) (splitY.symm q) q' :=
      fun p ↦ (Fintype.sum_equiv splitY.symm _ _ (fun _ ↦ rfl)).symm
    simp_rw [hinner, Fintype.sum_prod_type, hfactor_prod, hur_eq]
    have hswap :
        (∑ u₀ : X, ∑ x' : X'Type, ∑ v₀ : Y, ∑ y' : Y'Type,
          A u₀ v₀ * (C_val x' y' * (a_val y' u₀ * b_val x' v₀))) =
        ∑ x' : X'Type, ∑ y' : Y'Type,
          C_val x' y' * ∑ u₀ : X, ∑ v₀ : Y, (a_val y' u₀ * b_val x' v₀) * A u₀ v₀ := by
      have h1 : ∀ u₀ : X,
          (∑ x' : X'Type, ∑ v₀ : Y, ∑ y' : Y'Type,
            A u₀ v₀ * (C_val x' y' * (a_val y' u₀ * b_val x' v₀))) =
          ∑ x' : X'Type, ∑ y' : Y'Type,
            C_val x' y' * ∑ v₀ : Y, (a_val y' u₀ * b_val x' v₀) * A u₀ v₀ := by
        intro u₀
        refine sum_congr rfl fun x' _ ↦ ?_
        rw [sum_comm]
        refine sum_congr rfl fun y' _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun v₀ _ ↦ by ring
      simp_rw [h1]
      rw [sum_comm]
      refine sum_congr rfl fun x' _ ↦ ?_
      rw [sum_comm]
      refine sum_congr rfl fun y' _ ↦ ?_
      rw [← mul_sum]
    rw [hswap]
    simp_rw [bipartiteAvg_def]
    rw [mul_sum]
    refine sum_congr rfl fun x' _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun y' _ ↦ by ring
  have hM_ratio : (1 + ε) * μ * M_r ≤ M_r1 := by
    rw [← hM_seq_r, ← hM_seq_r1]
    exact hr_bound
  have hMr_pos : 0 < M_r := hM_seq_r ▸ hM_pos r.1
  have hMr_ge_mom : gridMoment l k A ≤ M_r := hM_seq_r ▸ hM_ge_mom r.1
  let S_C : ℝ := wPrime * ∑ x' : X'Type, ∑ y' : Y'Type, C_val x' y'
  have hMr_le_SC : M_r ≤ S_C := by
    dsimp [M_r, S_C]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun x' _ ↦ sum_le_sum fun y' _ ↦ ?_)
      hwPrime_pos.le
    exact mul_le_of_le_one_right (hC₀ x' y') (bipartiteAvg_le_one fun u₀ v₀ ↦
      (mul_le_mul (ha₁_val y' u₀) (hb₁_val x' v₀) (hb₀_val x' v₀) zero_le_one).trans_eq
        (one_mul 1))
  have hSC_le_one : S_C ≤ 1 := by
    dsimp [S_C]
    have h1_prime : (1 : ℝ) = wPrime * ∑ _x' : X'Type, ∑ _y' : Y'Type, (1 : ℝ) := by
      dsimp [wPrime]
      have hcardX' : Fintype.card X'Type = Fintype.card X ^ (l - 1) := by
        rw [Fintype.card_fun, Fintype.card_subtype_compl]; simp [Fintype.card_fin]
      have hcardY' : Fintype.card Y'Type = Fintype.card Y ^ (k - 1) := by
        rw [Fintype.card_fun, Fintype.card_subtype_compl]; simp [Fintype.card_fin]
      simp only [sum_const, card_univ, hcardX', hcardY', nsmul_eq_mul, mul_one, Nat.cast_pow]
      have hX1 : ((Fintype.card X : ℝ)⁻¹ * (Fintype.card X : ℝ)) ^ (l - 1) = 1 := by
        rw [inv_mul_cancel₀ hX_pos.ne', one_pow]
      have hY1 : ((Fintype.card Y : ℝ)⁻¹ * (Fintype.card Y : ℝ)) ^ (k - 1) = 1 := by
        rw [inv_mul_cancel₀ hY_pos.ne', one_pow]
      calc
        (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ = ((Fintype.card X : ℝ)⁻¹ * (Fintype.card X : ℝ)) ^ (l - 1) *
              ((Fintype.card Y : ℝ)⁻¹ * (Fintype.card Y : ℝ)) ^ (k - 1) := by rw [hX1, hY1]
        _ = (Fintype.card X : ℝ)⁻¹ ^ (l - 1) * (Fintype.card Y : ℝ)⁻¹ ^ (k - 1) *
              ((Fintype.card X : ℝ) ^ (l - 1) * (Fintype.card Y : ℝ) ^ (k - 1)) := by
            rw [mul_pow, mul_pow]; ring
    calc
      wPrime * ∑ x' : X'Type, ∑ y' : Y'Type, C_val x' y'
        ≤ wPrime * ∑ _x' : X'Type, ∑ _y' : Y'Type, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun x' _ ↦ sum_le_sum fun y' _ ↦ hC₁ x' y')
            hwPrime_pos.le
      _ = 1 := h1_prime.symm
  have hSC_pos : 0 < S_C := hMr_pos.trans_le hMr_le_SC
  have hdecomp : ∀ (x' : X'Type) (y' : Y'Type),
      ∃ (n_xy : ℕ) (c_xy : Fin n_xy → ℝ) (A_xy : Fin n_xy → Finset X) (B_xy : Fin n_xy → Finset Y),
        (∀ s, 0 ≤ c_xy s) ∧ (∑ s, c_xy s = 1) ∧
        ∀ u₀ v₀, a_val y' u₀ * b_val x' v₀ = ∑ s, c_xy s * rectIndicator (A_xy s) (B_xy s) u₀ v₀ :=
    fun x' y' ↦ exists_convexComb_rect_eq (ha₀_val y') (ha₁_val y') (hb₀_val x') (hb₁_val x')
  choose n_xy c_xy A_xy B_xy hc_xy0 hc_xy1 hrect_xy using hdecomp
  let eIdx :
      Fin (Fintype.card (Σ p : X'Type × Y'Type, Fin (n_xy p.1 p.2))) ≃
        Σ p : X'Type × Y'Type, Fin (n_xy p.1 p.2) :=
    (Fintype.equivFin (Σ p : X'Type × Y'Type, Fin (n_xy p.1 p.2))).symm
  let cTot : Fin (Fintype.card (Σ p : X'Type × Y'Type, Fin (n_xy p.1 p.2))) → ℝ := fun idx ↦
    S_C⁻¹ * wPrime * C_val (eIdx idx).1.1 (eIdx idx).1.2 *
      c_xy (eIdx idx).1.1 (eIdx idx).1.2 (eIdx idx).2
  let ATot : Fin (Fintype.card (Σ p : X'Type × Y'Type, Fin (n_xy p.1 p.2))) → Finset X :=
    fun idx ↦ A_xy (eIdx idx).1.1 (eIdx idx).1.2 (eIdx idx).2
  let BTot : Fin (Fintype.card (Σ p : X'Type × Y'Type, Fin (n_xy p.1 p.2))) → Finset Y :=
    fun idx ↦ B_xy (eIdx idx).1.1 (eIdx idx).1.2 (eIdx idx).2
  have hcTot0 : ∀ idx, 0 ≤ cTot idx := fun idx ↦
    mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hSC_pos.le) hwPrime_pos.le)
      (hC₀ _ _)) (hc_xy0 _ _ _)
  have hcTot1 : ∑ idx, cTot idx = 1 := by
    rw [Fintype.sum_equiv eIdx _
      (fun q : Σ p : X'Type × Y'Type, Fin (n_xy p.1 p.2) ↦
        S_C⁻¹ * wPrime * C_val q.1.1 q.1.2 * c_xy q.1.1 q.1.2 q.2)
      (fun _ ↦ rfl), Fintype.sum_sigma]
    have hinner : ∀ p : X'Type × Y'Type,
        (∑ s : Fin (n_xy p.1 p.2), S_C⁻¹ * wPrime * C_val p.1 p.2 * c_xy p.1 p.2 s) =
          S_C⁻¹ * wPrime * C_val p.1 p.2 := by
      intro p; rw [← mul_sum, hc_xy1 p.1 p.2, mul_one]
    simp_rw [hinner, Fintype.sum_prod_type]
    have hfactor :
        (∑ x' : X'Type, ∑ y' : Y'Type, S_C⁻¹ * wPrime * C_val x' y') =
          S_C⁻¹ * (wPrime * ∑ x' : X'Type, ∑ y' : Y'Type, C_val x' y') := by
      simp_rw [mul_assoc S_C⁻¹ wPrime, ← mul_sum]
    rw [hfactor]
    exact inv_mul_cancel₀ hSC_pos.ne'
  have hF_tot : ∀ u₀ v₀,
      (∑ idx, cTot idx * rectIndicator (ATot idx) (BTot idx) u₀ v₀) =
        S_C⁻¹ * wPrime *
          ∑ x' : X'Type, ∑ y' : Y'Type, C_val x' y' * (a_val y' u₀ * b_val x' v₀) := by
    intro u₀ v₀
    rw [Fintype.sum_equiv eIdx _
      (fun q : Σ p : X'Type × Y'Type, Fin (n_xy p.1 p.2) ↦
        (S_C⁻¹ * wPrime * C_val q.1.1 q.1.2 * c_xy q.1.1 q.1.2 q.2) *
          rectIndicator (A_xy q.1.1 q.1.2 q.2) (B_xy q.1.1 q.1.2 q.2) u₀ v₀)
      (fun _ ↦ rfl), Fintype.sum_sigma]
    have hinner : ∀ p : X'Type × Y'Type,
        (∑ s : Fin (n_xy p.1 p.2),
          (S_C⁻¹ * wPrime * C_val p.1 p.2 * c_xy p.1 p.2 s) *
            rectIndicator (A_xy p.1 p.2 s) (B_xy p.1 p.2 s) u₀ v₀) =
          S_C⁻¹ * wPrime * C_val p.1 p.2 * (a_val p.2 u₀ * b_val p.1 v₀) := by
      intro p
      have hmul : ∀ s : Fin (n_xy p.1 p.2),
          (S_C⁻¹ * wPrime * C_val p.1 p.2 * c_xy p.1 p.2 s) *
            rectIndicator (A_xy p.1 p.2 s) (B_xy p.1 p.2 s) u₀ v₀ =
          (S_C⁻¹ * wPrime * C_val p.1 p.2) *
            (c_xy p.1 p.2 s * rectIndicator (A_xy p.1 p.2 s) (B_xy p.1 p.2 s) u₀ v₀) :=
        fun _ ↦ by ring
      simp_rw [hmul, ← mul_sum, ← hrect_xy p.1 p.2 u₀ v₀]
    simp_rw [hinner, Fintype.sum_prod_type]
    simp_rw [mul_assoc (S_C⁻¹ * wPrime), ← mul_sum]
  have havg_Ftot :
      bipartiteAvg (fun u₀ v₀ ↦ ∑ idx, cTot idx * rectIndicator (ATot idx) (BTot idx) u₀ v₀) =
        S_C⁻¹ * M_r := by
    simp_rw [hF_tot]
    rw [bipartiteAvg_def]
    dsimp [M_r]
    have hswap :
        (∑ u₀ : X, ∑ v₀ : Y, S_C⁻¹ * wPrime * ∑ x' : X'Type, ∑ y' : Y'Type,
          C_val x' y' * (a_val y' u₀ * b_val x' v₀)) =
        S_C⁻¹ * wPrime * ∑ x' : X'Type, ∑ y' : Y'Type,
          C_val x' y' * ∑ u₀ : X, ∑ v₀ : Y, a_val y' u₀ * b_val x' v₀ := by
      have h1 : ∀ u₀ : X,
          (∑ v₀ : Y, S_C⁻¹ * wPrime * ∑ x' : X'Type, ∑ y' : Y'Type,
            C_val x' y' * (a_val y' u₀ * b_val x' v₀)) =
          S_C⁻¹ * wPrime * ∑ x' : X'Type, ∑ y' : Y'Type,
            C_val x' y' * ∑ v₀ : Y, a_val y' u₀ * b_val x' v₀ := by
        intro u₀
        rw [← mul_sum, sum_comm]
        congr 1
        refine sum_congr rfl fun x' _ ↦ ?_
        rw [sum_comm]
        refine sum_congr rfl fun y' _ ↦ ?_
        rw [← mul_sum]
      simp_rw [h1]
      rw [← mul_sum, sum_comm]
      congr 1
      refine sum_congr rfl fun x' _ ↦ ?_
      rw [sum_comm]
      refine sum_congr rfl fun y' _ ↦ ?_
      rw [← mul_sum]
    rw [hswap]
    simp_rw [bipartiteAvg_def]
    rw [mul_left_comm ((Fintype.card X : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹) (S_C⁻¹ * wPrime),
      mul_assoc S_C⁻¹ wPrime]
    congr 2
    rw [mul_sum]
    refine sum_congr rfl fun x' _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun y' _ ↦ by ring
  let D : X → Y → ℝ := fun u₀ v₀ ↦ A u₀ v₀ / μ
  have hDΔ : ∀ u₀ v₀, D u₀ v₀ ≤ 1 / μ := fun u₀ v₀ ↦
    div_le_div_of_nonneg_right (hA₁ u₀ v₀) hμ_pos.le
  have havg_Ftot_D :
      bipartiteAvg (fun u₀ v₀ ↦
        (∑ idx, cTot idx * rectIndicator (ATot idx) (BTot idx) u₀ v₀) * D u₀ v₀) =
        S_C⁻¹ * μ⁻¹ * M_r1 := by
    simp_rw [hF_tot]
    rw [bipartiteAvg_def]
    dsimp [D, M_r1]
    have hterm_rw : ∀ u₀ v₀,
        (S_C⁻¹ * wPrime * ∑ x' : X'Type, ∑ y' : Y'Type,
          C_val x' y' * (a_val y' u₀ * b_val x' v₀)) * (A u₀ v₀ / μ) =
        S_C⁻¹ * μ⁻¹ * wPrime * ∑ x' : X'Type, ∑ y' : Y'Type,
          C_val x' y' * ((a_val y' u₀ * b_val x' v₀) * A u₀ v₀) := by
      intro u₀ v₀
      rw [div_eq_mul_inv, mul_assoc (S_C⁻¹ * wPrime)]
      have h1 : (∑ x' : X'Type, ∑ y' : Y'Type, C_val x' y' * (a_val y' u₀ * b_val x' v₀)) *
          (A u₀ v₀ * μ⁻¹) =
          μ⁻¹ * ∑ x' : X'Type, ∑ y' : Y'Type,
            C_val x' y' * ((a_val y' u₀ * b_val x' v₀) * A u₀ v₀) := by
        rw [sum_mul, mul_sum]
        refine sum_congr rfl fun x' _ ↦ ?_
        rw [sum_mul, mul_sum]
        refine sum_congr rfl fun y' _ ↦ by ring
      rw [h1]
      ring
    simp_rw [hterm_rw]
    have hswap :
        (∑ u₀ : X, ∑ v₀ : Y, S_C⁻¹ * μ⁻¹ * wPrime * ∑ x' : X'Type, ∑ y' : Y'Type,
          C_val x' y' * ((a_val y' u₀ * b_val x' v₀) * A u₀ v₀)) =
        S_C⁻¹ * μ⁻¹ * wPrime * ∑ x' : X'Type, ∑ y' : Y'Type,
          C_val x' y' * ∑ u₀ : X, ∑ v₀ : Y, (a_val y' u₀ * b_val x' v₀) * A u₀ v₀ := by
      have h1 : ∀ u₀ : X,
          (∑ v₀ : Y, S_C⁻¹ * μ⁻¹ * wPrime * ∑ x' : X'Type, ∑ y' : Y'Type,
            C_val x' y' * ((a_val y' u₀ * b_val x' v₀) * A u₀ v₀)) =
          S_C⁻¹ * μ⁻¹ * wPrime * ∑ x' : X'Type, ∑ y' : Y'Type,
            C_val x' y' * ∑ v₀ : Y, (a_val y' u₀ * b_val x' v₀) * A u₀ v₀ := by
        intro u₀
        rw [← mul_sum, sum_comm]
        congr 1
        refine sum_congr rfl fun x' _ ↦ ?_
        rw [sum_comm]
        refine sum_congr rfl fun y' _ ↦ ?_
        rw [← mul_sum]
      simp_rw [h1]
      rw [← mul_sum, sum_comm]
      congr 1
      refine sum_congr rfl fun x' _ ↦ ?_
      rw [sum_comm]
      refine sum_congr rfl fun y' _ ↦ ?_
      rw [← mul_sum]
    rw [hswap]
    simp_rw [bipartiteAvg_def]
    rw [mul_left_comm ((Fintype.card X : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹) (S_C⁻¹ * μ⁻¹ * wPrime),
      mul_assoc (S_C⁻¹ * μ⁻¹) wPrime]
    congr 2
    rw [mul_sum]
    refine sum_congr rfl fun x' _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun y' _ ↦ by ring
  let δ' : ℝ := S_C⁻¹ * M_r
  have hδ'_ge : μ ^ m ≤ δ' := by
    have hμm_le : μ ^ m ≤ gridMoment l k A :=
      (pow_le_pow_left₀ hμ_pos.le (by nlinarith) m).trans hmom_ge
    dsimp [δ']
    calc
      μ ^ m ≤ 1 * M_r := (one_mul M_r).symm ▸ (hμm_le.trans hMr_ge_mom)
      _ ≤ S_C⁻¹ * M_r := mul_le_mul_of_nonneg_right
          ((one_le_inv₀ hSC_pos).mpr hSC_le_one) hMr_pos.le
  have hδ'_pos : 0 < δ' := (pow_pos hμ_pos m).trans_le hδ'_ge
  have hcorr_tot :
      (1 + ε) * bipartiteAvg
          (fun u₀ v₀ ↦ ∑ idx, cTot idx * rectIndicator (ATot idx) (BTot idx) u₀ v₀) ≤
        bipartiteAvg (fun u₀ v₀ ↦
          (∑ idx, cTot idx * rectIndicator (ATot idx) (BTot idx) u₀ v₀) * D u₀ v₀) := by
    rw [havg_Ftot, havg_Ftot_D]
    have hmul : (1 + ε) * (S_C⁻¹ * M_r) = S_C⁻¹ * μ⁻¹ * ((1 + ε) * μ * M_r) := by
      field_simp [hSC_pos.ne', hμ_pos.ne']
    rw [hmul]
    exact mul_le_mul_of_nonneg_left hM_ratio
      (mul_nonneg (inv_nonneg.mpr hSC_pos.le) (inv_nonneg.mpr hμ_pos.le))
  obtain ⟨X', Y', hX'_ne, hY'_ne, hdens, havgD⟩ :=
    exists_rect_corr_ge_of_convexComb hcTot0 hcTot1 hDΔ (by positivity : 0 < 1 / μ) hδ'_pos
      (le_of_eq havg_Ftot.symm) hε hcorr_tot
  refine ⟨X', Y', hX'_ne, hY'_ne, ?_, ?_⟩
  · have hdens_bound : ε * δ ^ (l * k + 1) / 2 ≤ ε * δ' / (2 * (1 / μ)) := by
      have hpow_ge : δ ^ (l * k + 1) ≤ δ' * μ := by
        rw [pow_succ]
        exact mul_le_mul ((pow_le_pow_left₀ hδ.le hμ m).trans hδ'_ge) hμ
          hδ.le hδ'_pos.le
      calc
        ε * δ ^ (l * k + 1) / 2 ≤ ε * (δ' * μ) / 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_ge hε.le) zero_le_two
        _ = ε * δ' / (2 * (1 / μ)) := by field_simp [hμ_pos.ne']
    exact hdens_bound.trans hdens
  · have hsumD :
        ((#X' : ℝ) * (#Y' : ℝ))⁻¹ * ∑ u₀ ∈ X', ∑ v₀ ∈ Y', D u₀ v₀ =
          (((#X' : ℝ) * (#Y' : ℝ))⁻¹ * ∑ u₀ ∈ X', ∑ v₀ ∈ Y', A u₀ v₀) / μ := by
      dsimp [D]
      have hpull :
          (∑ u₀ ∈ X', ∑ v₀ ∈ Y', A u₀ v₀ / μ) = (∑ u₀ ∈ X', ∑ v₀ ∈ Y', A u₀ v₀) / μ := by
        simp_rw [div_eq_mul_inv, ← sum_mul]
      rw [hpull]
      ring
    rw [hsumD, le_div_iff₀ hμ_pos] at havgD
    exact havgD

/-- **Bipartite grid-norm sifting lemma** (non-strict): if `A : X → Y → ℝ` satisfies
`0 ≤ A x y ≤ 1`, `0 < δ ≤ bipartiteAvg A`, `0 < l`, `0 < k`, `0 ≤ ε`, and
`(1 + ε) * bipartiteAvg A ≤ gridNorm l k A`, then there exist nonempty subsets `X' : Finset X` and
`Y' : Finset Y` of density at least `ε * δ ^ (l * k + 1) / 2` on which the average of `A` is at
least `(1 + ε / 2) * bipartiteAvg A`. -/
theorem exists_rect_avg_ge_of_gridNorm_ge {A : X → Y → ℝ} {l k : ℕ} {δ ε : ℝ}
    (hA₀ : ∀ x y, 0 ≤ A x y) (hA₁ : ∀ x y, A x y ≤ 1)
    (hδ : 0 < δ) (hμ : δ ≤ bipartiteAvg A) (hl : 0 < l) (hk : 0 < k) (hε : 0 ≤ ε)
    (hnorm : (1 + ε) * bipartiteAvg A ≤ gridNorm l k A) :
    ∃ (X' : Finset X) (Y' : Finset Y),
      X'.Nonempty ∧ Y'.Nonempty ∧
      ε * δ ^ (l * k + 1) / 2 ≤
        ((#X' : ℝ) * (#Y' : ℝ)) / ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ∧
      (1 + ε / 2) * bipartiteAvg A ≤ ((#X' : ℝ) * (#Y' : ℝ))⁻¹ * ∑ x ∈ X', ∑ y ∈ Y', A x y := by
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · have hμ_pos : 0 < bipartiteAvg A := hδ.trans_le hμ
    have : Nonempty X := by
      by_contra h
      rw [not_nonempty_iff] at h
      have h0 : bipartiteAvg A = 0 := by simp [bipartiteAvg_def]
      linarith
    have : Nonempty Y := by
      by_contra h
      rw [not_nonempty_iff] at h
      have h0 : bipartiteAvg A = 0 := by simp [bipartiteAvg_def]
      linarith
    refine ⟨univ, univ, univ_nonempty, univ_nonempty, by norm_num, ?_⟩
    simp only [zero_div, add_zero, one_mul, card_univ, bipartiteAvg_def]
    ring_nf
    exact le_rfl
  · exact exists_sifting_rect_aux hA₀ hA₁ hδ hμ hl hk hε_pos hnorm

/-- **Bipartite grid-norm sifting lemma** (strict): if `A : X → Y → ℝ` satisfies `0 ≤ A x y ≤ 1`,
`0 < δ ≤ bipartiteAvg A`, `0 < l`, `0 < k`, `0 < ε`, and
`(1 + ε) * bipartiteAvg A < gridNorm l k A`, then there exist nonempty subsets `X' : Finset X`
and `Y' : Finset Y` of density at least `ε * δ ^ (l * k + 1) / 2` on which the average of `A`
strictly exceeds `(1 + ε / 2) * bipartiteAvg A`. -/
theorem exists_rect_avg_gt_of_gridNorm_gt {A : X → Y → ℝ} {l k : ℕ} {δ ε : ℝ}
    (hA₀ : ∀ x y, 0 ≤ A x y) (hA₁ : ∀ x y, A x y ≤ 1)
    (hδ : 0 < δ) (hμ : δ ≤ bipartiteAvg A) (hl : 0 < l) (hk : 0 < k) (hε : 0 < ε)
    (hnorm : (1 + ε) * bipartiteAvg A < gridNorm l k A) :
    ∃ (X' : Finset X) (Y' : Finset Y),
      X'.Nonempty ∧ Y'.Nonempty ∧
      ε * δ ^ (l * k + 1) / 2 ≤
        ((#X' : ℝ) * (#Y' : ℝ)) / ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ∧
      (1 + ε / 2) * bipartiteAvg A < ((#X' : ℝ) * (#Y' : ℝ))⁻¹ * ∑ x ∈ X', ∑ y ∈ Y', A x y := by
  have hμ_pos : 0 < bipartiteAvg A := hδ.trans_le hμ
  let ε' : ℝ := (gridNorm l k A / bipartiteAvg A) - 1
  have hε_lt : ε < ε' := by
    dsimp [ε']
    rw [lt_sub_iff_add_lt, add_comm, lt_div_iff₀ hμ_pos]
    exact hnorm
  have hε'_pos : 0 < ε' := hε.trans hε_lt
  have hnorm' : (1 + ε') * bipartiteAvg A ≤ gridNorm l k A := by
    dsimp [ε']
    rw [add_sub_cancel, div_mul_cancel₀ _ hμ_pos.ne']
  obtain ⟨X', Y', hX', hY', hdens, havg⟩ :=
    exists_sifting_rect_aux hA₀ hA₁ hδ hμ hl hk hε'_pos hnorm'
  refine ⟨X', Y', hX', hY', ?_, ?_⟩
  · have hpow_nonneg : 0 ≤ δ ^ (l * k + 1) := pow_nonneg hδ.le _
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hε_lt.le hpow_nonneg)
      zero_le_two).trans hdens
  · have hlt : (1 + ε / 2) * bipartiteAvg A < (1 + ε' / 2) * bipartiteAvg A :=
      mul_lt_mul_of_pos_right (by linarith) hμ_pos
    exact hlt.trans_le havg

/-- A bipartite kernel `A : X → Y → ℝ` is `(r, ε)`-spread if every nonempty combinatorial
rectangle `X' ×ˢ Y'` of relative density at least `2 ^ (-r)` has average `A`-value at most
`(1 + ε) * bipartiteAvg A`. -/
def IsBipartiteSpread (A : X → Y → ℝ) (r ε : ℝ) : Prop :=
  ∀ (X' : Finset X) (Y' : Finset Y),
    X'.Nonempty → Y'.Nonempty →
    (2 : ℝ) ^ (-r) * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤ (#X' : ℝ) * (#Y' : ℝ) →
      ((#X' : ℝ) * (#Y' : ℝ))⁻¹ * ∑ x ∈ X', ∑ y ∈ Y', A x y ≤ (1 + ε) * bipartiteAvg A

/-- Definitional unfolding of `Finset.IsBipartiteSpread`. -/
theorem isBipartiteSpread_def (A : X → Y → ℝ) (r ε : ℝ) :
    IsBipartiteSpread A r ε =
      ∀ (X' : Finset X) (Y' : Finset Y),
        X'.Nonempty → Y'.Nonempty →
        (2 : ℝ) ^ (-r) * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤ (#X' : ℝ) * (#Y' : ℝ) →
          ((#X' : ℝ) * (#Y' : ℝ))⁻¹ * ∑ x ∈ X', ∑ y ∈ Y', A x y ≤ (1 + ε) * bipartiteAvg A :=
  (rfl)

/-- Characterization of `Finset.IsBipartiteSpread`. -/
theorem isBipartiteSpread_iff {A : X → Y → ℝ} {r ε : ℝ} :
    IsBipartiteSpread A r ε ↔
      ∀ (X' : Finset X) (Y' : Finset Y),
        X'.Nonempty → Y'.Nonempty →
        (2 : ℝ) ^ (-r) * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤ (#X' : ℝ) * (#Y' : ℝ) →
          ((#X' : ℝ) * (#Y' : ℝ))⁻¹ * ∑ x ∈ X', ∑ y ∈ Y', A x y ≤ (1 + ε) * bipartiteAvg A :=
  (Iff.rfl)

/-- **Grid-norm bound for spread bipartite kernels**: if `A : X → Y → ℝ` satisfies `0 ≤ A x y ≤ 1`,
`0 < δ ≤ bipartiteAvg A`, `0 < l`, `0 < k`, `0 < ε`, `2 ^ (-r) ≤ ε * δ ^ (l * k + 1)`, and `A`
is `(r, ε)`-spread, then `gridNorm l k A ≤ (1 + 2 * ε) * bipartiteAvg A`. -/
theorem gridNorm_le_of_spread {A : X → Y → ℝ} {l k : ℕ} {r δ ε : ℝ}
    (hA₀ : ∀ x y, 0 ≤ A x y) (hA₁ : ∀ x y, A x y ≤ 1)
    (hδ : 0 < δ) (hμ : δ ≤ bipartiteAvg A) (hl : 0 < l) (hk : 0 < k) (hε : 0 < ε)
    (hr : (2 : ℝ) ^ (-r) ≤ ε * δ ^ (l * k + 1)) (hspread : IsBipartiteSpread A r ε) :
    gridNorm l k A ≤ (1 + 2 * ε) * bipartiteAvg A := by
  by_contra hgt
  push Not at hgt
  have hμ_pos : 0 < bipartiteAvg A := hδ.trans_le hμ
  have hXY_pos : (0 : ℝ) < (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) := by
    by_contra hle
    push Not at hle
    have h0 : (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) = 0 :=
      le_antisymm hle (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    rcases mul_eq_zero.mp h0 with hX | hY
    · have : IsEmpty X := Fintype.card_eq_zero_iff.mp (Nat.cast_eq_zero.mp hX)
      have h0' : bipartiteAvg A = 0 := by simp [bipartiteAvg_def]
      linarith
    · have : IsEmpty Y := Fintype.card_eq_zero_iff.mp (Nat.cast_eq_zero.mp hY)
      have h0' : bipartiteAvg A = 0 := by simp [bipartiteAvg_def]
      linarith
  obtain ⟨X', Y', hX', hY', hdens, havg⟩ :=
    exists_rect_avg_gt_of_gridNorm_gt hA₀ hA₁ hδ hμ hl hk (by linarith) hgt
  have hdens_ge : (2 : ℝ) ^ (-r) ≤
      ((#X' : ℝ) * (#Y' : ℝ)) / ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
    have heq : (2 * ε) * δ ^ (l * k + 1) / 2 = ε * δ ^ (l * k + 1) := by ring
    exact hr.trans (heq ▸ hdens)
  have hcard_ge :
      (2 : ℝ) ^ (-r) * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤ (#X' : ℝ) * (#Y' : ℝ) :=
    (le_div_iff₀ hXY_pos).mp hdens_ge
  have hle := hspread X' Y' hX' hY' hcard_ge
  have heq_eps : (1 + (2 * ε) / 2) * bipartiteAvg A = (1 + ε) * bipartiteAvg A := by ring
  linarith

end GridNormSifting

end Finset
