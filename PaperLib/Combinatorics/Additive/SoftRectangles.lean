module

public import PaperLib.Combinatorics.Additive.BipartiteGridNorm

/-!
# Discrete Layer-Cake Decomposition and Combinatorial Rectangle Pruning

This module proves the discrete layer-cake representation of `[0, 1]`-valued rank-one products
`a x * b y` as finite convex combinations of combinatorial rectangle indicators
`Finset.rectIndicator (A i) (B i)`, together with the non-strict and strict combinatorial
rectangle pruning lemmas for convex combinations correlating with a bounded nonnegative kernel.

## Main declarations

* `Finset.exists_convexComb_rect_eq`: discrete layer-cake representation of any `[0, 1]`-valued
  rank-one product `a x * b y` on finite types as a convex combination of `rectIndicator`.
* `Finset.exists_rect_corr_ge_of_convexComb`: non-strict combinatorial rectangle pruning for a
  convex combination of rectangle indicators correlating with a kernel `D` bounded above by
  `Δ > 0`.
* `Finset.exists_rect_corr_gt_of_convexComb`: strict combinatorial rectangle pruning corollary,
  proved under standard Lean axioms.
-/

public section

open scoped BigOperators

namespace Finset

section SoftRectangles

variable {X Y : Type*}

private lemma sum_fin_succ_sub {m : ℕ} (g : Fin (m + 1) → ℝ) :
    ∑ i : Fin m, (g i.succ - g i.castSucc) = g (Fin.last m) - g 0 := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ i : Fin m,
        g i.castSucc.succ - g i.castSucc.castSucc =
          (g ∘ Fin.castSucc) i.succ - (g ∘ Fin.castSucc) i.castSucc :=
      fun _ ↦ rfl
    simp_rw [hcast]
    rw [ih (g ∘ Fin.castSucc)]
    simp [Fin.succ_last]

private lemma exists_layerCake_oneDim [Finite X] [DecidableEq X] {a : X → ℝ}
    (ha₀ : ∀ x, 0 ≤ a x) (ha₁ : ∀ x, a x ≤ 1) :
    ∃ (m : ℕ) (w : Fin m → ℝ) (S : Fin m → Finset X),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      ∀ x, a x = ∑ i, w i * (if x ∈ S i then 1 else 0) := by
  classical
  have : Fintype X := Fintype.ofFinite X
  let T : Finset ℝ := insert 0 (insert 1 (univ.image a))
  have h0T : (0 : ℝ) ∈ T := mem_insert_self 0 _
  have h1T : (1 : ℝ) ∈ T := mem_insert_of_mem (mem_insert_self 1 _)
  have haT : ∀ x : X, a x ∈ T := fun x ↦
    mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem a (mem_univ x)))
  have hT_bounds : ∀ t ∈ T, 0 ≤ t ∧ t ≤ 1 := by
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact ⟨le_rfl, zero_le_one⟩
    · rcases mem_insert.mp ht with rfl | ht
      · exact ⟨zero_le_one, le_rfl⟩
      · rcases mem_image.mp ht with ⟨x, _, rfl⟩
        exact ⟨ha₀ x, ha₁ x⟩
  have hcard2 : 2 ≤ #T := by
    have hsub : ({0, 1} : Finset ℝ) ⊆ T := by
      intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · exact h0T
      · rcases mem_singleton.mp ht with rfl
        exact h1T
    calc
      2 = #({0, 1} : Finset ℝ) := by norm_num
      _ ≤ #T := card_le_card hsub
  let m : ℕ := #T - 1
  have hm_eq : #T = m + 1 := (Nat.sub_add_cancel (by omega)).symm
  let e : Fin (m + 1) ≃o T := T.orderIsoOfFin hm_eq
  let val : Fin (m + 1) → ℝ := fun i ↦ (e i).1
  have hval_mono : StrictMono val := fun i j hij ↦ e.strictMono hij
  have hval_mem : ∀ i, val i ∈ T := fun i ↦ (e i).2
  have hval0 : val 0 = 0 := by
    apply le_antisymm _ (hT_bounds _ (hval_mem 0)).1
    obtain ⟨i0, hi0⟩ := e.surjective ⟨0, h0T⟩
    have hi0_val : val i0 = 0 := congrArg Subtype.val hi0
    rw [← hi0_val]
    exact hval_mono.monotone (Fin.zero_le i0)
  have hval_last : val (Fin.last m) = 1 := by
    apply le_antisymm (hT_bounds _ (hval_mem (Fin.last m))).2
    obtain ⟨i1, hi1⟩ := e.surjective ⟨1, h1T⟩
    have hi1_val : val i1 = 1 := congrArg Subtype.val hi1
    rw [← hi1_val]
    exact hval_mono.monotone (Fin.le_last i1)
  refine ⟨m, fun i ↦ val i.succ - val i.castSucc,
    fun i ↦ univ.filter (fun x ↦ val i.succ ≤ a x), ?_, ?_, ?_⟩
  · intro i
    exact sub_nonneg.mpr (hval_mono.monotone (Fin.castSucc_le_succ i))
  · rw [sum_fin_succ_sub val, hval_last, hval0, sub_zero]
  · intro x
    obtain ⟨kx, hkx⟩ := e.surjective ⟨a x, haT x⟩
    have hkx_val : val kx = a x := congrArg Subtype.val hkx
    have hterm : ∀ i : Fin m,
        (val i.succ - val i.castSucc) *
            (if x ∈ univ.filter (fun y ↦ val i.succ ≤ a y) then 1 else 0) =
          if i.1 < kx.1 then val i.succ - val i.castSucc else 0 := by
      intro i
      have hiff : x ∈ univ.filter (fun y ↦ val i.succ ≤ a y) ↔ i.1 < kx.1 := by
        simp only [mem_filter, mem_univ, true_and, ← hkx_val, hval_mono.le_iff_le]
        exact ⟨fun h ↦ h, fun h ↦ h⟩
      by_cases h : i.1 < kx.1
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (hiff.mpr h) hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), mul_one]
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd (hiff.mp hp) h),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp h), mul_zero]
    simp_rw [hterm]
    have hsum_eq :
        (∑ i : Fin m, if i.1 < kx.1 then val i.succ - val i.castSucc else 0) =
          ∑ i : Fin kx.1,
            (val (Fin.castLE (Nat.le_of_lt_succ kx.2) i).succ -
              val (Fin.castLE (Nat.le_of_lt_succ kx.2) i).castSucc) := by
      rw [← sum_filter]
      refine sum_bij (fun i hi ↦ ⟨i.1, (mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro i _; exact mem_univ _
      · intro i₁ _ i₂ _ h
        ext
        exact Fin.mk.inj h
      · intro j _
        have hj_lt : j.1 < m := Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt_succ kx.2)
        refine ⟨⟨j.1, hj_lt⟩, mem_filter.mpr ⟨mem_univ _, j.2⟩, ?_⟩
        ext; rfl
      · intro i _; rfl
    rw [hsum_eq]
    let g : Fin (kx.1 + 1) → ℝ := fun j ↦ val (Fin.castLE kx.2 j)
    have hcast_step : ∀ j : Fin kx.1,
        val (Fin.castLE (Nat.le_of_lt_succ kx.2) j).succ -
          val (Fin.castLE (Nat.le_of_lt_succ kx.2) j).castSucc =
          g j.succ - g j.castSucc := by
      intro j
      dsimp [g]
      congr 2
    simp_rw [hcast_step]
    rw [sum_fin_succ_sub g]
    have hg_last : g (Fin.last kx.1) = val kx := by
      dsimp [g]; congr 1
    have hg0 : g 0 = val 0 := by
      dsimp [g]; congr 1
    rw [hg_last, hg0, hkx_val, hval0, sub_zero]

/-- **Discrete layer-cake decomposition of soft rectangles**: any rank-one product `a x * b y`
with `0 ≤ a x ≤ 1` and `0 ≤ b y ≤ 1` is a finite convex combination of indicator functions
`Finset.rectIndicator (A i) (B i)` of combinatorial rectangles. -/
theorem exists_convexComb_rect_eq [Finite X] [Finite Y] {a : X → ℝ} {b : Y → ℝ}
    (ha₀ : ∀ x, 0 ≤ a x) (ha₁ : ∀ x, a x ≤ 1) (hb₀ : ∀ y, 0 ≤ b y) (hb₁ : ∀ y, b y ≤ 1) :
    ∃ (n : ℕ) (c : Fin n → ℝ) (A : Fin n → Finset X) (B : Fin n → Finset Y),
      (∀ i, 0 ≤ c i) ∧ (∑ i, c i = 1) ∧
      ∀ x y, a x * b y = ∑ i, c i * rectIndicator (A i) (B i) x y := by
  classical
  obtain ⟨m₁, w₁, S₁, hw₁₀, hw₁_sum, ha_eq⟩ := exists_layerCake_oneDim ha₀ ha₁
  obtain ⟨m₂, w₂, S₂, hw₂₀, hw₂_sum, hb_eq⟩ := exists_layerCake_oneDim hb₀ hb₁
  let e : Fin (m₁ * m₂) ≃ Fin m₁ × Fin m₂ := finProdFinEquiv.symm
  refine ⟨m₁ * m₂, fun i ↦ w₁ (e i).1 * w₂ (e i).2, fun i ↦ S₁ (e i).1, fun i ↦ S₂ (e i).2,
    ?_, ?_, ?_⟩
  · intro i
    exact mul_nonneg (hw₁₀ _) (hw₂₀ _)
  · rw [Fintype.sum_equiv e _ (fun p : Fin m₁ × Fin m₂ ↦ w₁ p.1 * w₂ p.2) (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    simp_rw [← mul_sum, hw₂_sum, mul_one, hw₁_sum]
  · intro x y
    rw [ha_eq x, hb_eq y, sum_mul_sum]
    symm
    rw [Fintype.sum_equiv e _
      (fun p : Fin m₁ × Fin m₂ ↦
        (w₁ p.1 * w₂ p.2) * rectIndicator (S₁ p.1) (S₂ p.2) x y)
      (fun _ ↦ rfl), Fintype.sum_prod_type]
    symm
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    by_cases hx : x ∈ S₁ i <;> by_cases hy : y ∈ S₂ j <;> simp [hx, hy]

variable [Fintype X] [Fintype Y]

/-- **Combinatorial rectangle pruning** (non-strict): if a convex combination `F` of rectangle
indicators has average at least `δ > 0` and correlates with a kernel `D` bounded above by
`Δ > 0` by at least `(1 + ε) * avg F`, then some nonempty rectangle `X' ×ˢ Y'` has density at
least `ε * δ / (2 * Δ)` and average `D`-value at least `1 + ε / 2`. -/
theorem exists_rect_corr_ge_of_convexComb {n : ℕ} {c : Fin n → ℝ}
    {A : Fin n → Finset X} {B : Fin n → Finset Y} {D : X → Y → ℝ} {δ ε Δ : ℝ}
    (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∑ i, c i = 1)
    (hDΔ : ∀ x y, D x y ≤ Δ) (hΔ : 0 < Δ)
    (hδ : 0 < δ)
    (hFδ : δ ≤ bipartiteAvg (fun x y ↦ ∑ i, c i * rectIndicator (A i) (B i) x y))
    (hε : 0 < ε)
    (hcorr :
      (1 + ε) * bipartiteAvg (fun x y ↦ ∑ i, c i * rectIndicator (A i) (B i) x y) ≤
        bipartiteAvg (fun x y ↦ (∑ i, c i * rectIndicator (A i) (B i) x y) * D x y)) :
    ∃ (X' : Finset X) (Y' : Finset Y),
      X'.Nonempty ∧ Y'.Nonempty ∧
      ε * δ / (2 * Δ) ≤ ((#X' : ℝ) * (#Y' : ℝ)) / ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ∧
      1 + ε / 2 ≤ ((#X' : ℝ) * (#Y' : ℝ))⁻¹ * ∑ x ∈ X', ∑ y ∈ Y', D x y := by
  classical
  have hF_pos : 0 < bipartiteAvg (fun x y ↦ ∑ i, c i * rectIndicator (A i) (B i) x y) :=
    hδ.trans_le hFδ
  have hXY_pos : (0 : ℝ) < (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) := by
    by_contra hle
    push Not at hle
    have h0 : (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) = 0 :=
      le_antisymm hle (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    rcases mul_eq_zero.mp h0 with hX | hY
    · have : IsEmpty X := Fintype.card_eq_zero_iff.mp (Nat.cast_eq_zero.mp hX)
      simp [bipartiteAvg_def] at hF_pos
    · have : IsEmpty Y := Fintype.card_eq_zero_iff.mp (Nat.cast_eq_zero.mp hY)
      simp [bipartiteAvg_def] at hF_pos
  let μ : Fin n → ℝ := fun i ↦
    ((#(A i) : ℝ) * (#(B i) : ℝ)) / ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))
  let ν : Fin n → ℝ := fun i ↦ bipartiteAvg (fun x y ↦ rectIndicator (A i) (B i) x y * D x y)
  have hF_expand :
      bipartiteAvg (fun x y ↦ ∑ i, c i * rectIndicator (A i) (B i) x y) =
        ∑ i : Fin n, c i * μ i := by
    rw [bipartiteAvg_linear_comb]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [bipartiteAvg_rectIndicator]
  have hFD_expand :
      bipartiteAvg (fun x y ↦ (∑ i, c i * rectIndicator (A i) (B i) x y) * D x y) =
        ∑ i : Fin n, c i * ν i := by
    have hrew : (fun x y ↦ (∑ i, c i * rectIndicator (A i) (B i) x y) * D x y) =
        (fun x y ↦ ∑ i, c i * (rectIndicator (A i) (B i) x y * D x y)) := by
      ext x y
      rw [sum_mul]
      refine sum_congr rfl fun i _ ↦ by ring
    rw [hrew, bipartiteAvg_linear_comb]
  have hν_le : ∀ i, ν i ≤ Δ * μ i := by
    intro i
    dsimp [ν, μ]
    rw [← bipartiteAvg_rectIndicator (A i) (B i), bipartiteAvg_def, bipartiteAvg_def]
    have hmul :
        Δ * ((Fintype.card X : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹ *
          ∑ x : X, ∑ y : Y, rectIndicator (A i) (B i) x y) =
        (Fintype.card X : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹ *
          ∑ x : X, ∑ y : Y, rectIndicator (A i) (B i) x y * Δ := by
      rw [mul_left_comm Δ, mul_sum]
      congr 1
      refine sum_congr rfl fun x _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ ↦ by ring
    rw [hmul]
    refine mul_le_mul_of_nonneg_left
      (sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_left (hDΔ x y) (rectIndicator_nonneg (A i) (B i) x y))
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (inv_nonneg.mpr (Nat.cast_nonneg _)))
  let thresh : ℝ := ε * δ / (2 * Δ)
  let I_good : Finset (Fin n) := univ.filter (fun i ↦ thresh ≤ μ i)
  let I_small : Finset (Fin n) := univ.filter (fun i ↦ ¬ thresh ≤ μ i)
  have hsmall_bound : ∑ i ∈ I_small, c i * ν i ≤ ε * δ / 2 := by
    have hstep1 : ∑ i ∈ I_small, c i * ν i ≤ ∑ i ∈ I_small, c i * (ε * δ / 2) := by
      refine sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hc₀ i)
      have hlt : μ i < thresh := lt_of_not_ge (mem_filter.mp hi).2
      calc
        ν i ≤ Δ * μ i := hν_le i
        _ ≤ Δ * thresh := mul_le_mul_of_nonneg_left hlt.le hΔ.le
        _ = ε * δ / 2 := by dsimp [thresh]; field_simp [hΔ.ne']
    calc
      ∑ i ∈ I_small, c i * ν i ≤ ∑ i ∈ I_small, c i * (ε * δ / 2) := hstep1
      _ = (∑ i ∈ I_small, c i) * (ε * δ / 2) := (sum_mul _ _ _).symm
      _ ≤ (∑ i : Fin n, c i) * (ε * δ / 2) :=
          mul_le_mul_of_nonneg_right (sum_le_univ_sum_of_nonneg hc₀) (by positivity)
      _ = ε * δ / 2 := by rw [hc₁, one_mul]
  have hsplit_FD : (∑ i : Fin n, c i * ν i) =
      (∑ i ∈ I_good, c i * ν i) + (∑ i ∈ I_small, c i * ν i) :=
    (sum_filter_add_sum_filter_not univ (fun i ↦ thresh ≤ μ i) (fun i ↦ c i * ν i)).symm
  have hsplit_F : (∑ i : Fin n, c i * μ i) =
      (∑ i ∈ I_good, c i * μ i) + (∑ i ∈ I_small, c i * μ i) :=
    (sum_filter_add_sum_filter_not univ (fun i ↦ thresh ≤ μ i) (fun i ↦ c i * μ i)).symm
  have hμ_nonneg : ∀ i, 0 ≤ μ i := fun i ↦
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hXY_pos.le
  have h1 : (1 + ε) * (∑ i : Fin n, c i * μ i) ≤ ∑ i : Fin n, c i * ν i := by
    rwa [← hF_expand, ← hFD_expand]
  have h2 : (ε / 2) * δ ≤ (ε / 2) * (∑ i : Fin n, c i * μ i) := by
    rw [← hF_expand]
    exact mul_le_mul_of_nonneg_left hFδ (by positivity)
  have h4 : ε * δ / 2 = (ε / 2) * δ := by ring
  have hgood_ge : (1 + ε / 2) * (∑ i ∈ I_good, c i * μ i) ≤ ∑ i ∈ I_good, c i * ν i := by
    have h3 : (1 + ε / 2) * (∑ i ∈ I_good, c i * μ i) ≤
        (1 + ε / 2) * (∑ i : Fin n, c i * μ i) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [hsplit_F]
      exact le_add_of_nonneg_right (sum_nonneg fun i _ ↦ mul_nonneg (hc₀ i) (hμ_nonneg i))
    linarith
  have hgood_pos : 0 < ∑ i ∈ I_good, c i * ν i := by
    have hsum_pos : 0 < ∑ i : Fin n, c i * μ i := hF_expand ▸ hF_pos
    have hpos_eps : 0 < (ε / 2) * ∑ i : Fin n, c i * μ i := mul_pos (by positivity) hsum_pos
    have hge_half : (1 + ε / 2) * (∑ i : Fin n, c i * μ i) ≤ ∑ i ∈ I_good, c i * ν i := by
      linarith
    linarith
  by_contra hno
  push Not at hno
  have hstrict : ∑ i ∈ I_good, c i * ν i < (1 + ε / 2) * (∑ i ∈ I_good, c i * μ i) := by
    rw [mul_sum]
    have hle_each : ∀ i ∈ I_good, c i * ν i ≤ (1 + ε / 2) * (c i * μ i) := by
      intro i hi
      by_cases hci : c i = 0
      · simp [hci]
      · have hci_pos : 0 < c i := lt_of_le_of_ne (hc₀ i) (Ne.symm hci)
        have hμi_ge : thresh ≤ μ i := (mem_filter.mp hi).2
        have hμi_pos : 0 < μ i := (by positivity : 0 < thresh).trans_le hμi_ge
        have hcard_prod_pos : (0 : ℝ) < (#(A i) : ℝ) * (#(B i) : ℝ) :=
          (div_pos_iff_of_pos_right hXY_pos).mp hμi_pos
        have hA_ne : (A i).Nonempty := by
          rw [nonempty_iff_ne_empty]; intro hA0; simp [hA0] at hcard_prod_pos
        have hB_ne : (B i).Nonempty := by
          rw [nonempty_iff_ne_empty]; intro hB0; simp [hB0] at hcard_prod_pos
        have havg_lt := hno (A i) (B i) hA_ne hB_ne hμi_ge
        have hA_ne0 : (#(A i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA_ne.card_pos.ne'
        have hB_ne0 : (#(B i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB_ne.card_pos.ne'
        have hν_eq : ν i =
            μ i * (((#(A i) : ℝ) * (#(B i) : ℝ))⁻¹ * ∑ x ∈ A i, ∑ y ∈ B i, D x y) := by
          dsimp [ν, μ]
          rw [bipartiteAvg_rectIndicator_mul]
          field_simp [hXY_pos.ne', hA_ne0, hB_ne0]
        rw [hν_eq]
        have hmul_lt := mul_lt_mul_of_pos_left havg_lt (mul_pos hci_pos hμi_pos)
        linarith [show (1 + ε / 2) * (c i * μ i) = c i * μ i * (1 + ε / 2) by ring]
    obtain ⟨i₀, hi₀, hci₀_pos⟩ : ∃ i₀ ∈ I_good, 0 < c i₀ := by
      by_contra hall0
      push Not at hall0
      have hzero : ∑ i ∈ I_good, c i * ν i = 0 := by
        refine sum_eq_zero fun i hi ↦ ?_
        have hci0 : c i = 0 := le_antisymm (hall0 i hi) (hc₀ i)
        simp [hci0]
      linarith
    have hμi₀_ge : thresh ≤ μ i₀ := (mem_filter.mp hi₀).2
    have hμi₀_pos : 0 < μ i₀ := (by positivity : 0 < thresh).trans_le hμi₀_ge
    have hcard_prod_pos : (0 : ℝ) < (#(A i₀) : ℝ) * (#(B i₀) : ℝ) :=
      (div_pos_iff_of_pos_right hXY_pos).mp hμi₀_pos
    have hA_ne : (A i₀).Nonempty := by
      rw [nonempty_iff_ne_empty]; intro hA0; simp [hA0] at hcard_prod_pos
    have hB_ne : (B i₀).Nonempty := by
      rw [nonempty_iff_ne_empty]; intro hB0; simp [hB0] at hcard_prod_pos
    have havg_lt := hno (A i₀) (B i₀) hA_ne hB_ne hμi₀_ge
    have hA_ne0 : (#(A i₀) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA_ne.card_pos.ne'
    have hB_ne0 : (#(B i₀) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB_ne.card_pos.ne'
    have hν_eq : ν i₀ =
        μ i₀ * (((#(A i₀) : ℝ) * (#(B i₀) : ℝ))⁻¹ * ∑ x ∈ A i₀, ∑ y ∈ B i₀, D x y) := by
      dsimp [ν, μ]
      rw [bipartiteAvg_rectIndicator_mul]
      field_simp [hXY_pos.ne', hA_ne0, hB_ne0]
    have hlt_i₀ : c i₀ * ν i₀ < (1 + ε / 2) * (c i₀ * μ i₀) := by
      rw [hν_eq]
      have hmul_lt := mul_lt_mul_of_pos_left havg_lt (mul_pos hci₀_pos hμi₀_pos)
      linarith [show (1 + ε / 2) * (c i₀ * μ i₀) = c i₀ * μ i₀ * (1 + ε / 2) by ring]
    exact sum_lt_sum hle_each ⟨i₀, hi₀, hlt_i₀⟩
  linarith

/-- Strict correlation version of `Finset.exists_rect_corr_ge_of_convexComb`. -/
theorem exists_rect_corr_gt_of_convexComb {n : ℕ} {c : Fin n → ℝ}
    {A : Fin n → Finset X} {B : Fin n → Finset Y} {D : X → Y → ℝ} {δ ε Δ : ℝ}
    (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∑ i, c i = 1)
    (hDΔ : ∀ x y, D x y ≤ Δ) (hΔ : 0 < Δ)
    (hδ : 0 < δ)
    (hFδ : δ ≤ bipartiteAvg (fun x y ↦ ∑ i, c i * rectIndicator (A i) (B i) x y))
    (hε : 0 < ε)
    (hcorr :
      (1 + ε) * bipartiteAvg (fun x y ↦ ∑ i, c i * rectIndicator (A i) (B i) x y) <
        bipartiteAvg (fun x y ↦ (∑ i, c i * rectIndicator (A i) (B i) x y) * D x y)) :
    ∃ (X' : Finset X) (Y' : Finset Y),
      X'.Nonempty ∧ Y'.Nonempty ∧
      ε * δ / (2 * Δ) ≤ ((#X' : ℝ) * (#Y' : ℝ)) / ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ∧
      1 + ε / 2 < ((#X' : ℝ) * (#Y' : ℝ))⁻¹ * ∑ x ∈ X', ∑ y ∈ Y', D x y := by
  let F : X → Y → ℝ := fun x y ↦ ∑ i, c i * rectIndicator (A i) (B i) x y
  have hF_pos : 0 < bipartiteAvg F := hδ.trans_le hFδ
  let ε' : ℝ := (bipartiteAvg (fun x y ↦ F x y * D x y) / bipartiteAvg F) - 1
  have hε_lt : ε < ε' := by
    dsimp [ε']
    rw [lt_sub_iff_add_lt, add_comm, lt_div_iff₀ hF_pos]
    exact hcorr
  have hε'_pos : 0 < ε' := hε.trans hε_lt
  have hcorr' : (1 + ε') * bipartiteAvg F ≤ bipartiteAvg (fun x y ↦ F x y * D x y) := by
    dsimp [ε']
    rw [add_sub_cancel, div_mul_cancel₀ _ hF_pos.ne']
  obtain ⟨X', Y', hX', hY', hdens, havg⟩ :=
    exists_rect_corr_ge_of_convexComb hc₀ hc₁ hDΔ hΔ hδ hFδ hε'_pos hcorr'
  refine ⟨X', Y', hX', hY', ?_, ?_⟩
  · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hε_lt.le hδ.le)
      (by positivity)).trans hdens
  · linarith

end SoftRectangles

end Finset
