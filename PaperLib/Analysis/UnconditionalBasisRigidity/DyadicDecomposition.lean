module

public import PaperLib.Analysis.UnconditionalBasisRigidity.DyadicMaximal

/-!
# Dyadic Spine-Offshoot Partition and Self-Reproducibility

This module establishes the spine + offshoot partition of `DyadicRect d` ($1 \le d$), exact
isometric additivity of `dyadicSquarePow` over offshoots, and explicit bijections witnessing
self-reproducibility and absorption for `dyadicSquarePow p` ($0 < p \le 2$):

- `PolydiscHardy.dyadicSquarePow_empty`, `PolydiscHardy.dyadicSquarePow_union_le`
- `PolydiscHardy.offshootInterval`, `PolydiscHardy.offshoot`,
  `PolydiscHardy.dyadicSquarePow_biUnion_offshoot`
- `PolydiscHardy.selfReproEquiv`, `PolydiscHardy.dyadicSquarePow_selfReproEquiv`
- `PolydiscHardy.binarySplitEquiv`, `PolydiscHardy.dyadicSquarePow_binarySplitEquiv`
- `PolydiscHardy.absorbEquiv`, `PolydiscHardy.dyadicSquarePow_absorbEquiv`
-/

public section

open Finset Function

namespace PolydiscHardy

/-! ### Section 2: Basic properties of `dyadicSquarePow`, spine + offshoot partition -/

theorem dyadicSquarePow_empty {d : ℕ} {p : ℝ} (hp : 0 < p) (w : DyadicRect d → ℝ) :
    dyadicSquarePow p ∅ w = 0 := by
  let N := DyadicRect.maxLevel (∅ : Finset (DyadicRect d))
  rw [dyadicSquarePow_eq_gridAvg p ∅ w (le_refl N)]
  have hpt : ∀ x : Fin d → Fin (2 ^ N), (dyadicSqAt p ∅ w N x) ^ (p / 2) = 0 := fun x ↦ by
    rw [dyadicSqAt_def, sum_empty, Real.zero_rpow (half_pos hp).ne']
  simp_rw [hpt, dyadicGridAvg_const]

theorem dyadicSquarePow_union_le {d : ℕ} {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2)
    (F₁ F₂ : Finset (DyadicRect d)) (w : DyadicRect d → ℝ) :
    dyadicSquarePow p (F₁ ∪ F₂) w ≤ dyadicSquarePow p F₁ w + dyadicSquarePow p F₂ w := by
  classical
  let N := max (DyadicRect.maxLevel (F₁ ∪ F₂))
    (max (DyadicRect.maxLevel F₁) (DyadicRect.maxLevel F₂))
  have hNu : DyadicRect.maxLevel (F₁ ∪ F₂) ≤ N := le_max_left _ _
  have hN1 : DyadicRect.maxLevel F₁ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hN2 : DyadicRect.maxLevel F₂ ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  rw [dyadicSquarePow_eq_gridAvg p (F₁ ∪ F₂) w hNu,
    dyadicSquarePow_eq_gridAvg p F₁ w hN1,
    dyadicSquarePow_eq_gridAvg p F₂ w hN2, ← dyadicGridAvg_add]
  refine dyadicGridAvg_mono N fun x ↦ ?_
  have hsq_le : dyadicSqAt p (F₁ ∪ F₂) w N x ≤
      dyadicSqAt p F₁ w N x + dyadicSqAt p F₂ w N x := by
    rw [dyadicSqAt_def, dyadicSqAt_def, dyadicSqAt_def]
    have hnn : ∀ R : DyadicRect d,
        0 ≤ (if R.memGrid x then (w R) ^ 2 * R.vol ^ (-(2 / p)) else 0) := fun R ↦ by
      split_ifs
      · exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg R.vol_nonneg _)
      · exact le_rfl
    have hunion := sum_union_inter (s₁ := F₁) (s₂ := F₂)
      (f := fun R ↦ if R.memGrid x then (w R) ^ 2 * R.vol ^ (-(2 / p)) else 0)
    have hinter : 0 ≤ ∑ R ∈ F₁ ∩ F₂,
        if R.memGrid x then (w R) ^ 2 * R.vol ^ (-(2 / p)) else 0 := sum_nonneg fun R _ ↦ hnn R
    linarith
  have hpow := Real.rpow_le_rpow (dyadicSqAt_nonneg _ _ _ _ _) hsq_le (half_pos hp).le
  exact hpow.trans (Real.rpow_add_le_add_rpow (dyadicSqAt_nonneg _ _ _ _ _)
    (dyadicSqAt_nonneg _ _ _ _ _) (half_pos hp).le (by linarith))

/-- Map `I ⊆ [0, 1)` affinely into the `m`-th offshoot `[2 ^ (-(m + 1)), 2 ^ (-m))`. -/
def offshootInterval (m : ℕ) (I : DyadicInterval) : DyadicInterval :=
  ⟨m + 1 + I.level, ⟨2 ^ I.level + I.pos.1, by
    have h1 : 2 ^ I.level + I.pos.1 < 2 ^ (I.level + 1) := by
      have := I.pos.2; rw [pow_succ]; omega
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right two_pos (by omega))⟩⟩

@[simp] theorem offshootInterval_level (m : ℕ) (I : DyadicInterval) :
    (offshootInterval m I).level = m + 1 + I.level := by
  unfold offshootInterval; rfl

@[simp] theorem offshootInterval_pos (m : ℕ) (I : DyadicInterval) :
    (offshootInterval m I).pos.1 = 2 ^ I.level + I.pos.1 := by
  unfold offshootInterval; rfl

theorem offshootInterval_pos_ne_zero (m : ℕ) (I : DyadicInterval) :
    (offshootInterval m I).pos.1 ≠ 0 := by
  rw [offshootInterval_pos]; positivity

theorem offshootInterval_len (m : ℕ) (I : DyadicInterval) :
    (offshootInterval m I).len = ((2 : ℝ) ^ (m + 1))⁻¹ * I.len := by
  rw [DyadicInterval.len_def, DyadicInterval.len_def, offshootInterval_level, pow_add, mul_inv]

theorem offshootInterval_injective {m₁ m₂ : ℕ} {I₁ I₂ : DyadicInterval}
    (heq : offshootInterval m₁ I₁ = offshootInterval m₂ I₂) : m₁ = m₂ ∧ I₁ = I₂ := by
  have hlv : m₁ + 1 + I₁.level = m₂ + 1 + I₂.level := by
    have := congrArg DyadicInterval.level heq
    rwa [offshootInterval_level, offshootInterval_level] at this
  have hps : 2 ^ I₁.level + I₁.pos.1 = 2 ^ I₂.level + I₂.pos.1 := by
    have := congrArg (fun J ↦ J.pos.1) heq
    rwa [offshootInterval_pos, offshootInterval_pos] at this
  have hlog : ∀ I : DyadicInterval, Nat.log 2 (2 ^ I.level + I.pos.1) = I.level := fun I ↦ by
    apply le_antisymm
    · refine Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow one_lt_two
        (Nat.ne_of_gt (Nat.add_pos_left (by positivity) _))).mpr ?_)
      rw [pow_succ]; have := I.pos.2; omega
    · exact Nat.le_log_of_pow_le one_lt_two (Nat.le_add_right _ _)
  have hIlv : I₁.level = I₂.level := by rw [← hlog I₁, hps, hlog I₂]
  have hm : m₁ = m₂ := by omega
  have hI : I₁ = I₂ := by
    cases I₁; cases I₂; dsimp only at hIlv hps; subst hIlv
    congr 1; exact Fin.ext (by omega)
  exact ⟨hm, hI⟩

/-- Every dyadic interval with `pos > 0` is uniquely an offshoot interval. -/
def invOffshootInterval (I : DyadicInterval) (h : 0 < I.pos.1) : ℕ × DyadicInterval :=
  let l := Nat.log 2 I.pos.1
  have hl_lt : l < I.level :=
    (Nat.log_lt_iff_lt_pow one_lt_two h.ne').mpr I.pos.2
  have hpow_le : 2 ^ l ≤ I.pos.1 := Nat.pow_log_le_self 2 h.ne'
  have hlt_pow : I.pos.1 < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self one_lt_two I.pos.1
  (I.level - l - 1, ⟨l, ⟨I.pos.1 - 2 ^ l, by rw [pow_succ] at hlt_pow; omega⟩⟩)

theorem offshootInterval_invOffshootInterval (I : DyadicInterval) (h : 0 < I.pos.1) :
    offshootInterval (invOffshootInterval I h).1 (invOffshootInterval I h).2 = I := by
  let l := Nat.log 2 I.pos.1
  have hl_lt : l < I.level := (Nat.log_lt_iff_lt_pow one_lt_two h.ne').mpr I.pos.2
  have hpow_le : 2 ^ l ≤ I.pos.1 := Nat.pow_log_le_self 2 h.ne'
  cases I with | mk lv p =>
  dsimp only [invOffshootInterval, offshootInterval] at *
  have hlv : lv - l - 1 + 1 + l = lv := by omega
  have hps : 2 ^ l + (p.1 - 2 ^ l) = p.1 := by omega
  congr 1
  exact (Fin.heq_ext_iff (congrArg (2 ^ ·) hlv)).mpr hps

theorem invOffshootInterval_offshootInterval (m : ℕ) (I : DyadicInterval) :
    invOffshootInterval (offshootInterval m I)
      (Nat.pos_of_ne_zero (offshootInterval_pos_ne_zero m I)) = (m, I) := by
  have h := offshootInterval_invOffshootInterval (offshootInterval m I)
    (Nat.pos_of_ne_zero (offshootInterval_pos_ne_zero m I))
  have ⟨h1, h2⟩ := offshootInterval_injective h
  exact Prod.ext h1 h2

/-- Lift `offshootInterval m` to coordinate `0` of `DyadicRect d` (`1 ≤ d`). -/
def offshoot {d : ℕ} (hd : 1 ≤ d) (m : ℕ) (R : DyadicRect d) : DyadicRect d :=
  Function.update R ⟨0, hd⟩ (offshootInterval m (R ⟨0, hd⟩))

theorem offshoot_apply_zero {d : ℕ} (hd : 1 ≤ d) (m : ℕ) (R : DyadicRect d) :
    offshoot hd m R ⟨0, hd⟩ = offshootInterval m (R ⟨0, hd⟩) := by
  simp [offshoot]

theorem offshoot_apply_ne {d : ℕ} (hd : 1 ≤ d) (m : ℕ) (R : DyadicRect d)
    {i : Fin d} (hi : i ≠ ⟨0, hd⟩) : offshoot hd m R i = R i := by
  simp [offshoot, hi]

theorem offshoot_vol {d : ℕ} (hd : 1 ≤ d) (m : ℕ) (R : DyadicRect d) :
    (offshoot hd m R).vol = ((2 : ℝ) ^ (m + 1))⁻¹ * R.vol := by
  let i₀ : Fin d := ⟨0, hd⟩
  rw [DyadicRect.vol_def, DyadicRect.vol_def,
    ← mul_prod_erase univ (fun i ↦ (offshoot hd m R i).len) (mem_univ i₀),
    ← mul_prod_erase univ (fun i ↦ (R i).len) (mem_univ i₀),
    offshoot_apply_zero, offshootInterval_len]
  have hrest : ∏ i ∈ univ.erase i₀, (offshoot hd m R i).len = ∏ i ∈ univ.erase i₀, (R i).len :=
    prod_congr rfl fun i hi ↦ by rw [offshoot_apply_ne hd m R (mem_erase.mp hi).1]
  rw [hrest, mul_assoc]

theorem offshoot_injective {d : ℕ} (hd : 1 ≤ d) {m₁ m₂ : ℕ} {R₁ R₂ : DyadicRect d}
    (heq : offshoot hd m₁ R₁ = offshoot hd m₂ R₂) : m₁ = m₂ ∧ R₁ = R₂ := by
  have h0 : offshootInterval m₁ (R₁ ⟨0, hd⟩) = offshootInterval m₂ (R₂ ⟨0, hd⟩) := by
    have := congrFun heq ⟨0, hd⟩; simpa [offshoot] using this
  obtain ⟨hm, hR0⟩ := offshootInterval_injective h0
  have hR : R₁ = R₂ := funext fun i ↦ by
    by_cases hi : i = ⟨0, hd⟩
    · subst hi; exact hR0
    · have := congrFun heq i; simpa [offshoot, hi] using this
  exact ⟨hm, hR⟩

/-- Spine predicate on `DyadicRect d`: coordinate `0` starts at `0`. -/
def isSpine {d : ℕ} (hd : 1 ≤ d) (R : DyadicRect d) : Prop :=
  (R ⟨0, hd⟩).pos.1 = 0

instance {d : ℕ} (hd : 1 ≤ d) : DecidablePred (isSpine hd) :=
  fun R ↦ inferInstanceAs (Decidable ((R ⟨0, hd⟩).pos.1 = 0))

theorem not_isSpine_offshoot {d : ℕ} (hd : 1 ≤ d) (m : ℕ) (R : DyadicRect d) :
    ¬ isSpine hd (offshoot hd m R) := by
  rw [isSpine, offshoot_apply_zero]; exact offshootInterval_pos_ne_zero m (R ⟨0, hd⟩)

private lemma sum_coarsen_eq {M N : ℕ} (hMN : M ≤ N) (g : Fin (2 ^ M) → ℝ) :
    ((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), g ⟨x.1 / 2 ^ (N - M), by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_sub_of_le hMN]; exact x.2⟩ =
      ((2 : ℝ) ^ M)⁻¹ * ∑ y : Fin (2 ^ M), g y := by
  let e : Fin (2 ^ M) × Fin (2 ^ (N - M)) ≃ Fin (2 ^ N) :=
    { toFun := fun p ↦ ⟨p.1.1 * 2 ^ (N - M) + p.2.1, by
        have h1 := p.1.2; have h2 := p.2.2
        have hpow : 2 ^ M * 2 ^ (N - M) = 2 ^ N := by rw [← pow_add, Nat.add_sub_of_le hMN]
        have hmul : (p.1.1 + 1) * 2 ^ (N - M) ≤ 2 ^ M * 2 ^ (N - M) :=
          Nat.mul_le_mul_right _ h1
        rw [add_mul, one_mul, hpow] at hmul; omega⟩
      invFun := fun x ↦
        (⟨x.1 / 2 ^ (N - M), by
            rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_sub_of_le hMN]
            exact x.2⟩,
         ⟨x.1 % 2 ^ (N - M), Nat.mod_lt _ (by positivity)⟩)
      left_inv := fun ⟨y, z⟩ ↦ by
        ext
        · change (y.1 * 2 ^ (N - M) + z.1) / 2 ^ (N - M) = y.1
          rw [mul_comm y.1, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt z.2, add_zero]
        · change (y.1 * 2 ^ (N - M) + z.1) % 2 ^ (N - M) = z.1
          rw [mul_comm y.1, Nat.mul_add_mod, Nat.mod_eq_of_lt z.2]
      right_inv := fun x ↦ by
        ext; change x.1 / 2 ^ (N - M) * 2 ^ (N - M) + x.1 % 2 ^ (N - M) = x.1
        rw [mul_comm, Nat.div_add_mod] }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  have hcomp : ∀ (y : Fin (2 ^ M)) (z : Fin (2 ^ (N - M))),
      (⟨(e (y, z)).1 / 2 ^ (N - M), by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_sub_of_le hMN]
        exact (e (y, z)).2⟩ : Fin (2 ^ M)) = y := fun y z ↦ by
    ext; change (y.1 * 2 ^ (N - M) + z.1) / 2 ^ (N - M) = y.1
    rw [mul_comm y.1, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt z.2, add_zero]
  simp_rw [hcomp, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  have hpow : (2 : ℝ) ^ N = (2 : ℝ) ^ M * (2 : ℝ) ^ (N - M) := by
    rw [← pow_add, Nat.add_sub_of_le hMN]
  rw [Nat.cast_pow, Nat.cast_ofNat, hpow]
  field_simp

/-- **Exact isometric additivity of `dyadicSquarePow` over offshoots**:
for `0 < p` and `1 ≤ d`, combining arbitrary finite families `F m` via `offshoot hd m` yields
exact additivity of `dyadicSquarePow p` with constant `1`. -/
theorem dyadicSquarePow_biUnion_offshoot {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p)
    (M : Finset ℕ) (F : ℕ → Finset (DyadicRect d)) (w : DyadicRect d → ℝ) :
    dyadicSquarePow p (M.biUnion fun m ↦ (F m).image (offshoot hd m)) w =
      ∑ m ∈ M, dyadicSquarePow p (F m) (fun R ↦ w (offshoot hd m R)) := by
  classical
  let U : Finset (DyadicRect d) := M.biUnion fun m ↦ (F m).image (offshoot hd m)
  let N : ℕ := max (DyadicRect.maxLevel U) (M.sup fun m ↦ m + 1 + DyadicRect.maxLevel (F m))
  have hNU : DyadicRect.maxLevel U ≤ N := le_max_left _ _
  have hNm : ∀ m ∈ M, m + 1 + DyadicRect.maxLevel (F m) ≤ N := fun m hm ↦
    (le_sup (f := fun m ↦ m + 1 + DyadicRect.maxLevel (F m)) hm).trans (le_max_right _ _)
  have hNF : ∀ m ∈ M, DyadicRect.maxLevel (F m) ≤ N := fun m hm ↦ by
    have := hNm m hm; omega
  rw [dyadicSquarePow_eq_gridAvg p U w hNU]
  let i₀ : Fin d := ⟨0, hd⟩
  let eCoord : (Fin d → Fin (2 ^ N)) ≃ Fin (2 ^ N) × ({i : Fin d // i ≠ i₀} → Fin (2 ^ N)) :=
    { toFun := fun x ↦ (x i₀, fun j ↦ x j.1)
      invFun := fun p i ↦ if h : i = i₀ then p.1 else p.2 ⟨i, h⟩
      left_inv := fun x ↦ funext fun i ↦ by
        dsimp only; split_ifs with h
        · subst h; rfl
        · rfl
      right_inv := fun ⟨x₀, x'⟩ ↦ Prod.ext (by simp) (funext fun j ↦ by simp [j.2]) }
  let Bm : ℕ → Finset (Fin (2 ^ N)) := fun m ↦
    univ.filter fun x₀ : Fin (2 ^ N) ↦ 2 ^ (N - (m + 1)) ≤ x₀.1 ∧ x₀.1 < 2 ^ (N - m)
  have hBm_disj : Set.PairwiseDisjoint (M : Set ℕ) Bm := by
    intro m₁ hm₁ m₂ hm₂ hne
    simp only [Function.onFun, disjoint_left]; intro x₀ h1 h2
    have h1' := (mem_filter.mp h1).2
    have h2' := (mem_filter.mp h2).2
    have hm1N : m₁ + 1 ≤ N := by have := hNm m₁ hm₁; omega
    have hm2N : m₂ + 1 ≤ N := by have := hNm m₂ hm₂; omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : 2 ^ (N - m₂) ≤ 2 ^ (N - (m₁ + 1)) :=
        Nat.pow_le_pow_right two_pos (by omega)
      omega
    · have hle : 2 ^ (N - m₁) ≤ 2 ^ (N - (m₂ + 1)) :=
        Nat.pow_le_pow_right two_pos (by omega)
      omega
  have hmem_off : ∀ {m : ℕ} (_ : m ∈ M) {R : DyadicRect d} (_ : R ∈ F m) (x₀ : Fin (2 ^ N)),
      (offshoot hd m R i₀).memGrid x₀ → x₀ ∈ Bm m := by
    intro m hm R hR x₀ hgrid
    have hlv : (R i₀).level ≤ DyadicRect.maxLevel (F m) := DyadicRect.level_le_maxLevel hR i₀
    have hNle : m + 1 + (R i₀).level ≤ N := by have := hNm m hm; omega
    rw [offshoot_apply_zero] at hgrid
    have hdiv : x₀.1 / 2 ^ (N - (m + 1 + (R i₀).level)) = 2 ^ (R i₀).level + (R i₀).pos.1 := hgrid.2
    let k := N - (m + 1 + (R i₀).level)
    have hk_pos : 0 < 2 ^ k := by positivity
    have hlo : (2 ^ (R i₀).level + (R i₀).pos.1) * 2 ^ k ≤ x₀.1 := by
      rw [← hdiv]; exact Nat.div_mul_le_self x₀.1 (2 ^ k)
    have hhi : x₀.1 < (2 ^ (R i₀).level + (R i₀).pos.1 + 1) * 2 ^ k := by
      have := Nat.lt_mul_div_succ x₀.1 hk_pos; rw [mul_comm, hdiv] at this; exact this
    have hpow1 : 2 ^ (R i₀).level * 2 ^ k = 2 ^ (N - (m + 1)) := by
      rw [← pow_add]; congr 1; omega
    have hpow2 : 2 ^ ((R i₀).level + 1) * 2 ^ k = 2 ^ (N - m) := by
      rw [← pow_add]; congr 1; omega
    refine mem_filter.mpr ⟨mem_univ x₀, ?_, ?_⟩
    · calc 2 ^ (N - (m + 1)) = 2 ^ (R i₀).level * 2 ^ k := hpow1.symm
        _ ≤ (2 ^ (R i₀).level + (R i₀).pos.1) * 2 ^ k :=
            Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
        _ ≤ x₀.1 := hlo
    · have hpos_le : 2 ^ (R i₀).level + (R i₀).pos.1 + 1 ≤ 2 ^ ((R i₀).level + 1) := by
        have := (R i₀).pos.2; rw [pow_succ]; omega
      exact lt_of_lt_of_le hhi ((Nat.mul_le_mul_right _ hpos_le).trans_eq hpow2)
  have hU_disj : Set.PairwiseDisjoint (M : Set ℕ) (fun m ↦ (F m).image (offshoot hd m)) := by
    intro m₁ _ m₂ _ hne
    simp only [Function.onFun, disjoint_left]; intro Q h1 h2
    obtain ⟨R₁, _, rfl⟩ := mem_image.mp h1
    obtain ⟨R₂, _, heq⟩ := mem_image.mp h2
    exact hne (offshoot_injective hd heq.symm).1
  rw [dyadicGridAvg_def, ← eCoord.symm.sum_comp, Fintype.sum_prod_type_right]
  have hinner_x' : ∀ x' : {i : Fin d // i ≠ i₀} → Fin (2 ^ N),
      ∑ x₀ : Fin (2 ^ N), (dyadicSqAt p U w N (eCoord.symm (x₀, x'))) ^ (p / 2) =
        ∑ m ∈ M, ∑ x₀ : Fin (2 ^ N),
          (dyadicSqAt p (F m) (fun R ↦ w (offshoot hd m R)) N
            (eCoord.symm (x₀, x'))) ^ (p / 2) := by
    intro x'
    have hsupp : ∑ x₀ : Fin (2 ^ N), (dyadicSqAt p U w N (eCoord.symm (x₀, x'))) ^ (p / 2) =
        ∑ x₀ ∈ M.biUnion Bm, (dyadicSqAt p U w N (eCoord.symm (x₀, x'))) ^ (p / 2) := by
      symm
      refine sum_subset (subset_univ _) fun x₀ _ hx_not ↦ ?_
      have hsq0 : dyadicSqAt p U w N (eCoord.symm (x₀, x')) = 0 := by
        rw [dyadicSqAt_def]
        refine sum_eq_zero fun Q hQ ↦ ?_
        obtain ⟨m, hm, hQimg⟩ := mem_biUnion.mp hQ
        obtain ⟨R, hR, rfl⟩ := mem_image.mp hQimg
        split_ifs with hmem
        · have hx0 : (offshoot hd m R i₀).memGrid x₀ := by simpa [eCoord] using hmem i₀
          exact False.elim (hx_not (mem_biUnion.mpr ⟨m, hm, hmem_off hm hR x₀ hx0⟩))
        · rfl
      rw [hsq0, Real.zero_rpow (half_pos hp).ne']
    rw [hsupp, sum_biUnion hBm_disj]
    refine sum_congr rfl fun m hm ↦ ?_
    have hm1N : m + 1 ≤ N := by have := hNm m hm; omega
    let K := N - (m + 1)
    have hpow_Nm : 2 ^ K + 2 ^ K = 2 ^ (N - m) := by
      have hsub : N - m = K + 1 := by omega
      rw [hsub, pow_succ]; omega
    have hle_Nm : 2 ^ (N - m) ≤ 2 ^ N := Nat.pow_le_pow_right two_pos (Nat.sub_le N m)
    let eB : Fin (2 ^ K) ≃ {x₀ : Fin (2 ^ N) // x₀ ∈ Bm m} :=
      { toFun := fun y ↦ ⟨⟨2 ^ K + y.1, by have := y.2; omega⟩,
          mem_filter.mpr ⟨mem_univ _, Nat.le_add_right _ _, by
            have := y.2; change 2 ^ K + y.1 < _; omega⟩⟩
        invFun := fun x ↦ ⟨x.1.1 - 2 ^ K, by
          have hx := (mem_filter.mp x.2).2; omega⟩
        left_inv := fun y ↦ by ext; dsimp only; omega
        right_inv := fun x ↦ by
          ext; dsimp only
          have hx := (mem_filter.mp x.2).2
          change 2 ^ K + (x.1.1 - 2 ^ K) = x.1.1
          have hge : 2 ^ K ≤ x.1.1 := hx.1
          omega }
    have hBm_sum : ∑ x₀ ∈ Bm m, (dyadicSqAt p U w N (eCoord.symm (x₀, x'))) ^ (p / 2) =
        ∑ y : Fin (2 ^ K), (dyadicSqAt p U w N (eCoord.symm ((eB y).1, x'))) ^ (p / 2) := by
      rw [← sum_coe_sort (Bm m), ← eB.sum_comp]
    rw [hBm_sum]
    have hpt_y : ∀ y : Fin (2 ^ K),
        (dyadicSqAt p U w N (eCoord.symm ((eB y).1, x'))) ^ (p / 2) =
          (2 : ℝ) ^ (m + 1) *
            (∑ R ∈ F m,
              if (∀ j : {i : Fin d // i ≠ i₀}, (R j.1).memGrid (x' j)) ∧ (R i₀).memGrid y then
                (w (offshoot hd m R)) ^ 2 * R.vol ^ (-(2 / p))
              else 0) ^ (p / 2) := fun y ↦ by
      have hsq_eq : dyadicSqAt p U w N (eCoord.symm ((eB y).1, x')) =
          (2 : ℝ) ^ (2 * ((m + 1 : ℕ) : ℝ) / p) *
            ∑ R ∈ F m,
              if (∀ j : {i : Fin d // i ≠ i₀}, (R j.1).memGrid (x' j)) ∧ (R i₀).memGrid y then
                (w (offshoot hd m R)) ^ 2 * R.vol ^ (-(2 / p))
              else 0 := by
        rw [dyadicSqAt_def, sum_biUnion hU_disj]
        rw [sum_eq_single m]
        · rw [sum_image (fun R₁ _ R₂ _ h ↦ (offshoot_injective hd h).2), mul_sum]
          refine sum_congr rfl fun R hR ↦ ?_
          have hmem_iff : (offshoot hd m R).memGrid (eCoord.symm ((eB y).1, x')) ↔
              (∀ j : {i : Fin d // i ≠ i₀}, (R j.1).memGrid (x' j)) ∧ (R i₀).memGrid y := by
            have hlv : (R i₀).level ≤ K := by
              have := DyadicRect.level_le_maxLevel hR i₀
              have := hNm m hm; omega
            have h0_iff : (offshoot hd m R i₀).memGrid (eB y).1 ↔ (R i₀).memGrid y := by
              rw [offshoot_apply_zero]
              have hsub_eq : N - (m + 1 + (R i₀).level) = K - (R i₀).level := by omega
              have hpow_K : 2 ^ K = 2 ^ (R i₀).level * 2 ^ (K - (R i₀).level) := by
                rw [← pow_add, Nat.add_sub_of_le hlv]
              have hdiv_eq : ∀ n : ℕ, (2 ^ K + n) / 2 ^ (K - (R i₀).level) =
                  2 ^ (R i₀).level + n / 2 ^ (K - (R i₀).level) := fun n ↦ by
                rw [hpow_K, mul_comm, Nat.mul_add_div (by positivity)]
              change m + 1 + (R i₀).level ≤ N ∧
                  (2 ^ K + y.1) / 2 ^ (N - (m + 1 + (R i₀).level)) =
                    2 ^ (R i₀).level + (R i₀).pos.1 ↔
                (R i₀).level ≤ K ∧ y.1 / 2 ^ (K - (R i₀).level) = (R i₀).pos.1
              rw [hsub_eq, hdiv_eq y.1]
              constructor
              · rintro ⟨_, hdiv⟩; exact ⟨hlv, by omega⟩
              · rintro ⟨_, hdiv⟩; exact ⟨by omega, by omega⟩
            constructor
            · intro h
              refine ⟨fun j ↦ ?_, h0_iff.mp (by simpa [eCoord] using h i₀)⟩
              have := h j.1; rw [offshoot_apply_ne hd m R j.2] at this
              simpa [eCoord, j.2] using this
            · rintro ⟨hrest, h0⟩ i
              by_cases hi : i = i₀
              · subst hi; simpa [eCoord] using h0_iff.mpr h0
              · rw [offshoot_apply_ne hd m R hi]; simpa [eCoord, hi] using hrest ⟨i, hi⟩
          simp only [hmem_iff]
          split_ifs
          · rw [offshoot_vol, Real.mul_rpow (by positivity) R.vol_nonneg,
              ← Real.rpow_natCast (2 : ℝ) (m + 1), ← Real.rpow_neg zero_le_two,
              ← Real.rpow_mul zero_le_two]
            have hexp : -(((m + 1 : ℕ) : ℝ)) * -(2 / p) = 2 * ((m + 1 : ℕ) : ℝ) / p := by ring
            rw [hexp]; ring
          · rw [mul_zero]
        · intro m' hm' hne
          refine sum_eq_zero fun Q hQ ↦ ?_
          obtain ⟨R, hR, rfl⟩ := mem_image.mp hQ
          split_ifs with hmem
          · have hx0 : (offshoot hd m' R i₀).memGrid (eB y).1 := by simpa [eCoord] using hmem i₀
            have h1 := (eB y).2
            have h2 := hmem_off hm' hR (eB y).1 hx0
            exact False.elim (disjoint_left.mp (hBm_disj hm hm' hne.symm) h1 h2)
          · rfl
        · intro hnot; exact False.elim (hnot hm)
      rw [hsq_eq, Real.mul_rpow (by positivity) (sum_nonneg fun R _ ↦ by
            split_ifs
            · exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg R.vol_nonneg _)
            · exact le_rfl),
        ← Real.rpow_mul zero_le_two,
        show 2 * ((m + 1 : ℕ) : ℝ) / p * (p / 2) = ((m + 1 : ℕ) : ℝ) by field_simp [hp.ne'],
        Real.rpow_natCast]
    simp_rw [hpt_y, ← mul_sum]
    let gK : Fin (2 ^ K) → ℝ := fun y ↦
      (∑ R ∈ F m,
        if (∀ j : {i : Fin d // i ≠ i₀}, (R j.1).memGrid (x' j)) ∧ (R i₀).memGrid y then
          (w (offshoot hd m R)) ^ 2 * R.vol ^ (-(2 / p))
        else 0) ^ (p / 2)
    have hcoarsen := sum_coarsen_eq (M := K) (N := N) (Nat.sub_le N (m + 1)) gK
    have hNsubK : N - K = m + 1 := by omega
    have hmatch : ∀ x₀ : Fin (2 ^ N),
        gK ⟨x₀.1 / 2 ^ (N - K), by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add,
            Nat.add_sub_of_le (Nat.sub_le N (m + 1))]
          exact x₀.2⟩ =
        (dyadicSqAt p (F m) (fun R ↦ w (offshoot hd m R)) N (eCoord.symm (x₀, x'))) ^ (p / 2) := by
      intro x₀
      dsimp only [gK]; congr 1
      rw [dyadicSqAt_def]
      refine sum_congr rfl fun R hR ↦ ?_
      have hlv : (R i₀).level ≤ K := by
        have := DyadicRect.level_le_maxLevel hR i₀
        have := hNm m hm; omega
      have hmem_iff :
          ((∀ j : {i : Fin d // i ≠ i₀}, (R j.1).memGrid (x' j)) ∧
            (R i₀).memGrid ⟨x₀.1 / 2 ^ (N - K), by
              rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add,
                Nat.add_sub_of_le (Nat.sub_le N (m + 1))]
              exact x₀.2⟩) ↔
          R.memGrid (eCoord.symm (x₀, x')) := by
        have h0_iff :
            (R i₀).memGrid ⟨x₀.1 / 2 ^ (N - K), by
              rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add,
                Nat.add_sub_of_le (Nat.sub_le N (m + 1))]
              exact x₀.2⟩ ↔ (R i₀).memGrid x₀ := by
          change (R i₀).level ≤ K ∧ (x₀.1 / 2 ^ (N - K)) / 2 ^ (K - (R i₀).level) = (R i₀).pos.1 ↔
            (R i₀).level ≤ N ∧ x₀.1 / 2 ^ (N - (R i₀).level) = (R i₀).pos.1
          rw [Nat.div_div_eq_div_mul, ← pow_add,
            show N - K + (K - (R i₀).level) = N - (R i₀).level by omega]
          exact ⟨fun ⟨_, h⟩ ↦ ⟨by omega, h⟩, fun ⟨_, h⟩ ↦ ⟨hlv, h⟩⟩
        constructor
        · rintro ⟨hrest, h0⟩ i
          by_cases hi : i = i₀
          · subst hi; simpa [eCoord] using h0_iff.mp h0
          · simpa [eCoord, hi] using hrest ⟨i, hi⟩
        · intro h
          exact ⟨fun j ↦ by simpa [eCoord, j.2] using h j.1,
            h0_iff.mpr (by simpa [eCoord] using h i₀)⟩
      simp only [hmem_iff]
    simp_rw [hmatch] at hcoarsen
    have h2N : (2 : ℝ) ^ N = (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ K := by
      rw [← pow_add, show m + 1 + K = N by omega]
    have h2K_ne : (2 : ℝ) ^ K ≠ 0 := by positivity
    have h2m_ne : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
    rw [h2N, mul_inv] at hcoarsen
    have hmul := congrArg (fun t ↦ (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ K * t) hcoarsen
    have hL : (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ K *
        (((2 : ℝ) ^ (m + 1))⁻¹ * ((2 : ℝ) ^ K)⁻¹ *
          ∑ x : Fin (2 ^ N),
            dyadicSqAt p (F m) (fun R ↦ w (offshoot hd m R)) N (eCoord.symm (x, x')) ^ (p / 2)) =
        ∑ x : Fin (2 ^ N),
          dyadicSqAt p (F m) (fun R ↦ w (offshoot hd m R)) N (eCoord.symm (x, x')) ^ (p / 2) := by
      field_simp
    have hR : (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ K * (((2 : ℝ) ^ K)⁻¹ * ∑ y : Fin (2 ^ K), gK y) =
        (2 : ℝ) ^ (m + 1) * ∑ y : Fin (2 ^ K), gK y := by
      field_simp
    rw [hL, hR] at hmul
    exact hmul.symm
  simp_rw [hinner_x']
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [dyadicSquarePow_eq_gridAvg p (F m) (fun R ↦ w (offshoot hd m R)) (hNF m hm),
    dyadicGridAvg_def, ← eCoord.symm.sum_comp, Fintype.sum_prod_type_right]

/-! ### Section 3: Explicit self-reproducibility and combinatorial Pełczyński decomposition -/

/-- Explicit self-reproducibility bijection `ℕ × DyadicRect d ≃ DyadicRect d` (`1 ≤ d`):
`(0, R)` fixes the spine and sends offshoot `m` to even offshoot `2 * m`;
`(n + 1, R)` sends all of `DyadicRect d` to odd offshoot `2 * n + 1`. -/
def selfReproEquiv {d : ℕ} (hd : 1 ≤ d) : ℕ × DyadicRect d ≃ DyadicRect d where
  toFun p :=
    match p.1 with
    | 0 =>
      if h : (p.2 ⟨0, hd⟩).pos.1 = 0 then p.2
      else
        let r := invOffshootInterval (p.2 ⟨0, hd⟩) (Nat.pos_of_ne_zero h)
        Function.update p.2 ⟨0, hd⟩ (offshootInterval (2 * r.1) r.2)
    | n + 1 => offshoot hd (2 * n + 1) p.2
  invFun R :=
    if h : (R ⟨0, hd⟩).pos.1 = 0 then (0, R)
    else
      let r := invOffshootInterval (R ⟨0, hd⟩) (Nat.pos_of_ne_zero h)
      if r.1 % 2 = 0 then
        (0, Function.update R ⟨0, hd⟩ (offshootInterval (r.1 / 2) r.2))
      else
        (r.1 / 2 + 1, Function.update R ⟨0, hd⟩ r.2)
  left_inv p := by
    rcases p with ⟨n, R⟩
    cases n with
    | zero =>
      dsimp only
      set Q : DyadicRect d :=
        if h : (R ⟨0, hd⟩).pos.1 = 0 then R
        else
          let r := invOffshootInterval (R ⟨0, hd⟩) (Nat.pos_of_ne_zero h)
          Function.update R ⟨0, hd⟩ (offshootInterval (2 * r.1) r.2)
      by_cases h0 : (R ⟨0, hd⟩).pos.1 = 0
      · have hQ : Q = R := by simp [Q, h0]
        rw [hQ]; simp [h0]
      · set r := invOffshootInterval (R ⟨0, hd⟩) (Nat.pos_of_ne_zero h0)
        have hQ : Q = Function.update R ⟨0, hd⟩ (offshootInterval (2 * r.1) r.2) := by
          simp [Q, h0, r]
        rw [hQ]
        have hne :
            (Function.update R ⟨0, hd⟩ (offshootInterval (2 * r.1) r.2) ⟨0, hd⟩).pos.1 ≠ 0 := by
          rw [Function.update_self]; exact offshootInterval_pos_ne_zero _ _
        simp only [hne, ↓reduceDIte]
        have hinv : invOffshootInterval
            (Function.update R ⟨0, hd⟩ (offshootInterval (2 * r.1) r.2) ⟨0, hd⟩)
            (Nat.pos_of_ne_zero hne) = (2 * r.1, r.2) := by
          simpa only [Function.update_self] using invOffshootInterval_offshootInterval (2 * r.1) r.2
        rw [hinv]
        have heven : (2 * r.1) % 2 = 0 := by omega
        have hdiv : (2 * r.1) / 2 = r.1 := by omega
        simp only [heven, ↓reduceIte, hdiv, Prod.mk.injEq, true_and]
        funext i
        by_cases hi : i = ⟨0, hd⟩
        · subst hi; simp only [Function.update_self]
          exact offshootInterval_invOffshootInterval (R ⟨0, hd⟩) (Nat.pos_of_ne_zero h0)
        · simp [hi]
    | succ n =>
      dsimp only
      have hne : (offshoot hd (2 * n + 1) R ⟨0, hd⟩).pos.1 ≠ 0 := by
        rw [offshoot_apply_zero]; exact offshootInterval_pos_ne_zero _ _
      simp only [hne, ↓reduceDIte]
      have hinv : invOffshootInterval (offshoot hd (2 * n + 1) R ⟨0, hd⟩)
          (Nat.pos_of_ne_zero hne) = (2 * n + 1, R ⟨0, hd⟩) := by
        simpa only [offshoot_apply_zero] using
          invOffshootInterval_offshootInterval (2 * n + 1) (R ⟨0, hd⟩)
      rw [hinv]
      have hodd : ¬ (2 * n + 1) % 2 = 0 := by omega
      have hdiv : (2 * n + 1) / 2 = n := by omega
      simp only [hodd, ↓reduceIte, hdiv, Prod.mk.injEq, true_and]
      funext i
      by_cases hi : i = ⟨0, hd⟩
      · subst hi; simp
      · simp [offshoot, hi]
  right_inv R := by
    dsimp only
    set q : ℕ × DyadicRect d :=
      if h : (R ⟨0, hd⟩).pos.1 = 0 then (0, R)
      else
        let r := invOffshootInterval (R ⟨0, hd⟩) (Nat.pos_of_ne_zero h)
        if r.1 % 2 = 0 then
          (0, Function.update R ⟨0, hd⟩ (offshootInterval (r.1 / 2) r.2))
        else
          (r.1 / 2 + 1, Function.update R ⟨0, hd⟩ r.2)
    by_cases h0 : (R ⟨0, hd⟩).pos.1 = 0
    · have hq : q = (0, R) := by simp [q, h0]
      rw [hq]; simp [h0]
    · set r := invOffshootInterval (R ⟨0, hd⟩) (Nat.pos_of_ne_zero h0)
      by_cases hev : r.1 % 2 = 0
      · have hq : q = (0, Function.update R ⟨0, hd⟩ (offshootInterval (r.1 / 2) r.2)) := by
          simp [q, h0, r, hev]
        rw [hq]; dsimp only
        have hne :
            (Function.update R ⟨0, hd⟩ (offshootInterval (r.1 / 2) r.2) ⟨0, hd⟩).pos.1 ≠ 0 := by
          rw [Function.update_self]; exact offshootInterval_pos_ne_zero _ _
        simp only [hne, ↓reduceDIte]
        have hinv : invOffshootInterval
            (Function.update R ⟨0, hd⟩ (offshootInterval (r.1 / 2) r.2) ⟨0, hd⟩)
            (Nat.pos_of_ne_zero hne) = (r.1 / 2, r.2) := by
          simpa only [Function.update_self] using invOffshootInterval_offshootInterval (r.1 / 2) r.2
        rw [hinv]
        have hmul : 2 * (r.1 / 2) = r.1 := by omega
        rw [hmul]
        funext i
        by_cases hi : i = ⟨0, hd⟩
        · subst hi; simp only [Function.update_self]
          exact offshootInterval_invOffshootInterval (R ⟨0, hd⟩) (Nat.pos_of_ne_zero h0)
        · simp [hi]
      · have hq : q = (r.1 / 2 + 1, Function.update R ⟨0, hd⟩ r.2) := by
          simp [q, h0, r, hev]
        rw [hq]; dsimp only
        have hmul : 2 * (r.1 / 2) + 1 = r.1 := by omega
        funext i
        by_cases hi : i = ⟨0, hd⟩
        · subst hi; simp only [offshoot_apply_zero, Function.update_self, hmul]
          exact offshootInterval_invOffshootInterval (R ⟨0, hd⟩) (Nat.pos_of_ne_zero h0)
        · simp [offshoot, hi]

/-- Universal constant-2 self-reproducibility of `dyadicSquarePow p` (`0 < p ≤ 2`, `1 ≤ d`) under
`selfReproEquiv hd`. -/
theorem dyadicSquarePow_selfReproEquiv {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2)
    (G : Finset (ℕ × DyadicRect d)) (w : DyadicRect d → ℝ) :
    (2 : ℝ)⁻¹ * ∑ n ∈ G.image Prod.fst,
          dyadicSquarePow p ((G.filter fun q ↦ q.1 = n).image Prod.snd)
            (fun R ↦ w (selfReproEquiv hd (n, R))) ≤
        dyadicSquarePow p (G.image (selfReproEquiv hd)) w ∧
      dyadicSquarePow p (G.image (selfReproEquiv hd)) w ≤
        2 * ∑ n ∈ G.image Prod.fst,
          dyadicSquarePow p ((G.filter fun q ↦ q.1 = n).image Prod.snd)
            (fun R ↦ w (selfReproEquiv hd (n, R))) := by
  classical
  let ρ := selfReproEquiv hd
  let slice : ℕ → Finset (DyadicRect d) := fun n ↦ (G.filter fun q ↦ q.1 = n).image Prod.snd
  change (2 : ℝ)⁻¹ * ∑ n ∈ G.image Prod.fst,
        dyadicSquarePow p (slice n) (fun R ↦ w (ρ (n, R))) ≤
      dyadicSquarePow p (G.image ρ) w ∧
    dyadicSquarePow p (G.image ρ) w ≤
      2 * ∑ n ∈ G.image Prod.fst,
        dyadicSquarePow p (slice n) (fun R ↦ w (ρ (n, R)))
  let Nset : Finset ℕ := G.image Prod.fst
  let F₀ : Finset (DyadicRect d) := slice 0
  let F₀_sp : Finset (DyadicRect d) := F₀.filter (isSpine hd)
  let F₀_off : Finset (DyadicRect d) := F₀.filter fun R ↦ ¬ isSpine hd R
  have hF₀_eq : F₀ = F₀_sp ∪ F₀_off := (filter_union_filter_not_eq (isSpine hd) F₀).symm
  have hρ_sp : ∀ R ∈ F₀_sp, ρ (0, R) = R := fun R hR ↦ by
    have hsp : (R ⟨0, hd⟩).pos.1 = 0 := (mem_filter.mp hR).2
    dsimp [ρ, selfReproEquiv]; simp only [hsp, ↓reduceDIte]
  let mOf : DyadicRect d → ℕ := fun R ↦
    if h : (R ⟨0, hd⟩).pos.1 = 0 then 0
    else (invOffshootInterval (R ⟨0, hd⟩) (Nat.pos_of_ne_zero h)).1
  let qOf : DyadicRect d → DyadicRect d := fun R ↦
    if h : (R ⟨0, hd⟩).pos.1 = 0 then R
    else Function.update R ⟨0, hd⟩ (invOffshootInterval (R ⟨0, hd⟩) (Nat.pos_of_ne_zero h)).2
  have hdecomp : ∀ R ∈ F₀_off,
      R = offshoot hd (mOf R) (qOf R) ∧ ρ (0, R) = offshoot hd (2 * mOf R) (qOf R) := by
    intro R hR
    have hne : (R ⟨0, hd⟩).pos.1 ≠ 0 := (mem_filter.mp hR).2
    have h1 : R = offshoot hd (mOf R) (qOf R) := by
      dsimp only [mOf, qOf]; simp only [hne, ↓reduceDIte]
      funext i; by_cases hi : i = ⟨0, hd⟩
      · subst hi; simp only [offshoot_apply_zero, Function.update_self]
        exact (offshootInterval_invOffshootInterval (R ⟨0, hd⟩) (Nat.pos_of_ne_zero hne)).symm
      · simp [offshoot, hi]
    have h2 : ρ (0, R) = offshoot hd (2 * mOf R) (qOf R) := by
      dsimp only [ρ, selfReproEquiv, mOf, qOf]
      simp only [Equiv.coe_fn_mk, hne, ↓reduceDIte]
      funext i; by_cases hi : i = ⟨0, hd⟩
      · subst hi; simp only [offshoot_apply_zero, Function.update_self]
      · simp only [offshoot_apply_ne hd _ _ hi, Function.update_of_ne hi]
    exact ⟨h1, h2⟩
  let Meven : Finset ℕ := F₀_off.image mOf
  let Geven : ℕ → Finset (DyadicRect d) := fun m ↦ (F₀_off.filter fun R ↦ mOf R = m).image qOf
  have hF₀_off_biU : F₀_off = Meven.biUnion fun m ↦ (Geven m).image (offshoot hd m) := by
    ext R; simp only [mem_biUnion, mem_image, Meven, Geven, mem_filter]
    constructor
    · intro hR
      exact ⟨mOf R, ⟨R, hR, rfl⟩, qOf R, ⟨R, ⟨hR, rfl⟩, rfl⟩, (hdecomp R hR).1.symm⟩
    · rintro ⟨m, _, Q, ⟨R', ⟨hR', hm'⟩, rfl⟩, rfl⟩
      rw [← hm', ← (hdecomp R' hR').1]; exact hR'
  have hρ_F₀_off_biU : F₀_off.image (fun R ↦ ρ (0, R)) =
      Meven.biUnion fun m ↦ (Geven m).image (offshoot hd (2 * m)) := by
    ext Q; simp only [mem_image, mem_biUnion, Meven, Geven, mem_filter]
    constructor
    · rintro ⟨R, hR, rfl⟩
      exact ⟨mOf R, ⟨R, hR, rfl⟩, qOf R, ⟨R, ⟨hR, rfl⟩, rfl⟩, (hdecomp R hR).2.symm⟩
    · rintro ⟨m, _, Q', ⟨R', ⟨hR', hm'⟩, rfl⟩, rfl⟩
      exact ⟨R', hR', by rw [← hm', (hdecomp R' hR').2]⟩
  have hF₀_off_eq :
      dyadicSquarePow p (F₀_off.image (fun R ↦ ρ (0, R))) w =
        dyadicSquarePow p F₀_off (fun R ↦ w (ρ (0, R))) := by
    have hM2 : F₀_off.image (fun R ↦ ρ (0, R)) =
        (Meven.image (fun m ↦ 2 * m)).biUnion fun k ↦ (Geven (k / 2)).image (offshoot hd k) := by
      rw [hρ_F₀_off_biU]
      ext Q; simp only [mem_biUnion, mem_image]
      constructor
      · rintro ⟨m, hm, R, hR, rfl⟩
        exact ⟨2 * m, ⟨m, hm, rfl⟩, R, by simpa [show (2 * m) / 2 = m by omega] using hR, rfl⟩
      · rintro ⟨k, ⟨m, hm, rfl⟩, R, hR, rfl⟩
        exact ⟨m, hm, R, by simpa [show (2 * m) / 2 = m by omega] using hR, rfl⟩
    rw [hM2, dyadicSquarePow_biUnion_offshoot hd hp,
      sum_image (fun a _ b _ h ↦ by omega),
      hF₀_off_biU, dyadicSquarePow_biUnion_offshoot hd hp]
    refine sum_congr rfl fun m hm ↦ ?_
    simp only [show (2 * m) / 2 = m by omega]
    refine dyadicSquarePow_congr p (Geven m) fun Q hQ ↦ ?_
    obtain ⟨R, hRfilt, rfl⟩ := mem_image.mp hQ
    rcases mem_filter.mp hRfilt with ⟨hRoff, hmR⟩
    rw [← hmR, ← (hdecomp R hRoff).1, (hdecomp R hRoff).2]
  let Npos : Finset ℕ := (Nset.filter fun n ↦ 0 < n).image fun n ↦ n - 1
  let Boff : Finset (DyadicRect d) :=
    F₀_off.image (fun R ↦ ρ (0, R)) ∪
      Npos.biUnion fun k ↦ (slice (k + 1)).image (offshoot hd (2 * k + 1))
  have hBoff_eq : dyadicSquarePow p Boff w =
      dyadicSquarePow p F₀_off (fun R ↦ w (ρ (0, R))) +
        ∑ k ∈ Npos, dyadicSquarePow p (slice (k + 1)) (fun R ↦ w (ρ (k + 1, R))) := by
    let Mall : Finset ℕ := Meven.image (fun m ↦ 2 * m) ∪ Npos.image (fun k ↦ 2 * k + 1)
    let Fall : ℕ → Finset (DyadicRect d) := fun r ↦
      if r % 2 = 0 then Geven (r / 2) else slice (r / 2 + 1)
    have hBoff_biU : Boff = Mall.biUnion fun r ↦ (Fall r).image (offshoot hd r) := by
      ext Q; simp only [Boff, Mall, Fall, mem_union, mem_biUnion, mem_image, hρ_F₀_off_biU]
      constructor
      · rintro (⟨m, hm, R, hR, rfl⟩ | ⟨k, hk, R, hR, rfl⟩)
        · refine ⟨2 * m, Or.inl ⟨m, hm, rfl⟩, R, ?_, rfl⟩
          simp only [show (2 * m) % 2 = 0 by omega, ↓reduceIte, show (2 * m) / 2 = m by omega]
          exact hR
        · refine ⟨2 * k + 1, Or.inr ⟨k, hk, rfl⟩, R, ?_, rfl⟩
          simp only [show ¬ (2 * k + 1) % 2 = 0 by omega, ↓reduceIte,
            show (2 * k + 1) / 2 = k by omega]
          exact hR
      · rintro ⟨r, (⟨m, hm, rfl⟩ | ⟨k, hk, rfl⟩), R, hR, rfl⟩
        · simp only [show (2 * m) % 2 = 0 by omega, ↓reduceIte,
            show (2 * m) / 2 = m by omega] at hR
          exact Or.inl ⟨m, hm, R, hR, rfl⟩
        · simp only [show ¬ (2 * k + 1) % 2 = 0 by omega, ↓reduceIte,
            show (2 * k + 1) / 2 = k by omega] at hR
          exact Or.inr ⟨k, hk, R, hR, rfl⟩
    have hdisj_ev_odd : Disjoint (Meven.image fun m ↦ 2 * m) (Npos.image fun k ↦ 2 * k + 1) := by
      rw [disjoint_left]; intro r h1 h2
      obtain ⟨m, _, rfl⟩ := mem_image.mp h1
      obtain ⟨k, _, heq⟩ := mem_image.mp h2; omega
    rw [hBoff_biU, dyadicSquarePow_biUnion_offshoot hd hp, sum_union hdisj_ev_odd]
    congr 1
    · rw [sum_image (fun a _ b _ h ↦ by omega)]
      rw [hF₀_off_eq.symm, hρ_F₀_off_biU,
        show (Meven.biUnion fun m ↦ (Geven m).image (offshoot hd (2 * m))) =
          (Meven.image fun m ↦ 2 * m).biUnion fun r ↦ (Geven (r / 2)).image (offshoot hd r) by
          ext Q; simp only [mem_biUnion, mem_image]
          constructor
          · rintro ⟨m, hm, R, hR, rfl⟩
            exact ⟨2 * m, ⟨m, hm, rfl⟩, R, by simpa [show (2 * m) / 2 = m by omega] using hR, rfl⟩
          · rintro ⟨r, ⟨m, hm, rfl⟩, R, hR, rfl⟩
            exact ⟨m, hm, R, by simpa [show (2 * m) / 2 = m by omega] using hR, rfl⟩,
        dyadicSquarePow_biUnion_offshoot hd hp]
      conv_rhs => rw [sum_image (fun a _ b _ h ↦ by omega)]
      refine sum_congr rfl fun m _ ↦ ?_
      dsimp only [Fall]
      simp only [show (2 * m) % 2 = 0 by omega, ↓reduceIte, show (2 * m) / 2 = m by omega]
    · rw [sum_image (fun a _ b _ h ↦ by omega)]
      refine sum_congr rfl fun k _ ↦ ?_
      dsimp only [Fall]
      simp only [show ¬ (2 * k + 1) % 2 = 0 by omega, ↓reduceIte,
        show (2 * k + 1) / 2 = k by omega]
      rfl
  have himg_eq : G.image ρ = F₀_sp ∪ Boff := by
    ext Q; simp only [mem_image, mem_union, Boff, mem_biUnion, Npos, Nset, mem_filter]
    constructor
    · rintro ⟨⟨n, R⟩, hG, rfl⟩
      cases n with
      | zero =>
        have hRF₀ : R ∈ F₀ := mem_image.mpr ⟨(0, R), mem_filter.mpr ⟨hG, rfl⟩, rfl⟩
        by_cases hsp : isSpine hd R
        · exact Or.inl (by
            have hmem : R ∈ F₀_sp := mem_filter.mpr ⟨hRF₀, hsp⟩
            rwa [hρ_sp R hmem])
        · exact Or.inr (Or.inl ⟨R, mem_filter.mpr ⟨hRF₀, hsp⟩, rfl⟩)
      | succ k =>
        refine Or.inr (Or.inr ⟨k, ⟨k + 1, ⟨⟨(k + 1, R), hG, rfl⟩, Nat.succ_pos k⟩, rfl⟩,
          R, mem_image.mpr ⟨(k + 1, R), mem_filter.mpr ⟨hG, rfl⟩, rfl⟩, rfl⟩)
    · rintro (hsp | ⟨R, hRoff, rfl⟩ | ⟨k, ⟨n, ⟨_, hn0⟩, rfl⟩, R, hRk, rfl⟩)
      · have hRF₀ : Q ∈ F₀ := (mem_filter.mp hsp).1
        obtain ⟨⟨n, R⟩, hfilt, rfl⟩ := mem_image.mp hRF₀
        rcases mem_filter.mp hfilt with ⟨hG, rfl⟩
        exact ⟨(0, R), hG, hρ_sp R hsp⟩
      · obtain ⟨⟨n, R'⟩, hfilt, rfl⟩ := mem_image.mp (mem_filter.mp hRoff).1
        rcases mem_filter.mp hfilt with ⟨hG, rfl⟩
        exact ⟨(0, R'), hG, rfl⟩
      · obtain ⟨⟨m, R'⟩, hfilt, rfl⟩ := mem_image.mp hRk
        rcases mem_filter.mp hfilt with ⟨hG, hm_eq⟩
        have hm' : m = (n - 1) + 1 := hm_eq
        refine ⟨(m, R'), hG, ?_⟩
        rw [hm']; rfl
  have hsum_split : ∑ n ∈ Nset, dyadicSquarePow p (slice n) (fun R ↦ w (ρ (n, R))) =
      dyadicSquarePow p F₀ (fun R ↦ w (ρ (0, R))) +
        ∑ k ∈ Npos, dyadicSquarePow p (slice (k + 1)) (fun R ↦ w (ρ (k + 1, R))) := by
    have hpos_sum : ∑ k ∈ Npos, dyadicSquarePow p (slice (k + 1)) (fun R ↦ w (ρ (k + 1, R))) =
        ∑ n ∈ Nset.filter (fun n ↦ 0 < n), dyadicSquarePow p (slice n) (fun R ↦ w (ρ (n, R))) := by
      dsimp only [Npos]
      rw [sum_image]
      · refine sum_congr rfl fun n hn ↦ ?_
        have hn0 : 0 < n := (mem_filter.mp hn).2
        rw [Nat.sub_add_cancel hn0]
      · intro a ha b hb h
        have ha0 : 0 < a := (mem_filter.mp (Finset.mem_coe.mp ha)).2
        have hb0 : 0 < b := (mem_filter.mp (Finset.mem_coe.mp hb)).2
        dsimp only at h; omega
    rw [hpos_sum, ← sum_filter_add_sum_filter_not Nset (fun n ↦ n = 0)]
    have hfilt_pos : Nset.filter (fun n ↦ ¬ n = 0) = Nset.filter (fun n ↦ 0 < n) :=
      filter_congr fun n _ ↦ by omega
    rw [hfilt_pos]
    congr 1
    by_cases h0 : 0 ∈ Nset
    · have hf0 : Nset.filter (fun n ↦ n = 0) = {0} := by
        ext n; simp only [mem_filter, mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ by subst h; exact ⟨h0, rfl⟩⟩
      rw [hf0, sum_singleton]
    · have hf0 : Nset.filter (fun n ↦ n = 0) = ∅ := by
        ext n; simp only [mem_filter, notMem_empty, iff_false, not_and]
        intro hn heq; exact h0 (heq ▸ hn)
      have hF₀_empty : F₀ = ∅ := by
        ext R; simp only [F₀, slice, mem_image, mem_filter, notMem_empty, iff_false, not_exists,
          not_and]
        rintro ⟨n, R'⟩ ⟨hG, rfl⟩ _; exact h0 (mem_image.mpr ⟨(0, R'), hG, rfl⟩)
      rw [hf0, sum_empty, hF₀_empty, dyadicSquarePow_empty hp]
  have hF₀_sp_eq : dyadicSquarePow p F₀_sp w = dyadicSquarePow p F₀_sp (fun R ↦ w (ρ (0, R))) :=
    dyadicSquarePow_congr p F₀_sp fun R hR ↦ by rw [hρ_sp R hR]
  have hF₀_le : dyadicSquarePow p F₀ (fun R ↦ w (ρ (0, R))) ≤
      dyadicSquarePow p F₀_sp (fun R ↦ w (ρ (0, R))) +
        dyadicSquarePow p F₀_off (fun R ↦ w (ρ (0, R))) := by
    rw [hF₀_eq]; exact dyadicSquarePow_union_le hp hp2 F₀_sp F₀_off _
  have hsp_le : dyadicSquarePow p F₀_sp (fun R ↦ w (ρ (0, R))) ≤
      dyadicSquarePow p F₀ (fun R ↦ w (ρ (0, R))) :=
    dyadicSquarePow_mono_subset hp (filter_subset _ _) _
  have hoff_le : dyadicSquarePow p F₀_off (fun R ↦ w (ρ (0, R))) ≤
      dyadicSquarePow p F₀ (fun R ↦ w (ρ (0, R))) :=
    dyadicSquarePow_mono_subset hp (filter_subset _ _) _
  have hsp_le_img : dyadicSquarePow p F₀_sp w ≤ dyadicSquarePow p (G.image ρ) w := by
    rw [himg_eq]; exact dyadicSquarePow_mono_subset hp subset_union_left w
  have hBoff_le_img : dyadicSquarePow p Boff w ≤ dyadicSquarePow p (G.image ρ) w := by
    rw [himg_eq]; exact dyadicSquarePow_mono_subset hp subset_union_right w
  have himg_le : dyadicSquarePow p (G.image ρ) w ≤
      dyadicSquarePow p F₀_sp w + dyadicSquarePow p Boff w := by
    rw [himg_eq]; exact dyadicSquarePow_union_le hp hp2 F₀_sp Boff w
  have hpos_nn : 0 ≤ ∑ k ∈ Npos, dyadicSquarePow p (slice (k + 1)) (fun R ↦ w (ρ (k + 1, R))) :=
    sum_nonneg fun k _ ↦ dyadicSquarePow_nonneg _ _ _
  constructor
  · rw [hsum_split]
    have h2le : dyadicSquarePow p F₀ (fun R ↦ w (ρ (0, R))) +
        ∑ k ∈ Npos, dyadicSquarePow p (slice (k + 1)) (fun R ↦ w (ρ (k + 1, R))) ≤
        2 * dyadicSquarePow p (G.image ρ) w := by linarith
    linarith
  · rw [hsum_split]; linarith

/-- Clean binary self-reproducibility bijection `DyadicRect d ⊕ DyadicRect d ≃ DyadicRect d`:
`inl R ↦ selfReproEquiv (0, R)` and `inr R ↦ selfReproEquiv (k + 1, Q)` where
`selfReproEquiv.symm R = (k, Q)`. -/
def binarySplitEquiv {d : ℕ} (hd : 1 ≤ d) : DyadicRect d ⊕ DyadicRect d ≃ DyadicRect d where
  toFun s :=
    match s with
    | .inl R => selfReproEquiv hd (0, R)
    | .inr R =>
      let p := (selfReproEquiv hd).symm R
      selfReproEquiv hd (p.1 + 1, p.2)
  invFun Q :=
    let p := (selfReproEquiv hd).symm Q
    match p.1 with
    | 0 => .inl p.2
    | k + 1 => .inr (selfReproEquiv hd (k, p.2))
  left_inv s := by
    cases s with
    | inl R => simp
    | inr R => simp
  right_inv Q := by
    dsimp only
    generalize hp : (selfReproEquiv hd).symm Q = p
    rcases p with ⟨n, R⟩
    have hQ : selfReproEquiv hd (n, R) = Q := by rw [← hp]; simp
    cases n with
    | zero => simpa using hQ
    | succ k => simpa using hQ

/-- Constant-4 equivalence for `binarySplitEquiv`:
`dyadicSquarePow p F₁ + dyadicSquarePow p F₂ ≍
  dyadicSquarePow p (image binarySplitEquiv (F₁ ⊕ F₂))`.
-/
theorem dyadicSquarePow_binarySplitEquiv {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2)
    (F₁ F₂ : Finset (DyadicRect d)) (w : DyadicRect d → ℝ) :
    (4 : ℝ)⁻¹ * (dyadicSquarePow p F₁ (fun R ↦ w (binarySplitEquiv hd (.inl R))) +
        dyadicSquarePow p F₂ (fun R ↦ w (binarySplitEquiv hd (.inr R)))) ≤
      dyadicSquarePow p (F₁.image (fun R ↦ binarySplitEquiv hd (.inl R)) ∪
        F₂.image (fun R ↦ binarySplitEquiv hd (.inr R))) w ∧
    dyadicSquarePow p (F₁.image (fun R ↦ binarySplitEquiv hd (.inl R)) ∪
        F₂.image (fun R ↦ binarySplitEquiv hd (.inr R))) w ≤
      4 * (dyadicSquarePow p F₁ (fun R ↦ w (binarySplitEquiv hd (.inl R))) +
        dyadicSquarePow p F₂ (fun R ↦ w (binarySplitEquiv hd (.inr R)))) := by
  classical
  let e := binarySplitEquiv hd
  change (4 : ℝ)⁻¹ * (dyadicSquarePow p F₁ (fun R ↦ w (e (.inl R))) +
        dyadicSquarePow p F₂ (fun R ↦ w (e (.inr R)))) ≤
      dyadicSquarePow p (F₁.image (fun R ↦ e (.inl R)) ∪ F₂.image (fun R ↦ e (.inr R))) w ∧
    dyadicSquarePow p (F₁.image (fun R ↦ e (.inl R)) ∪ F₂.image (fun R ↦ e (.inr R))) w ≤
      4 * (dyadicSquarePow p F₁ (fun R ↦ w (e (.inl R))) +
        dyadicSquarePow p F₂ (fun R ↦ w (e (.inr R))))
  let ρ := selfReproEquiv hd
  let G₂ : Finset (ℕ × DyadicRect d) := F₂.image ρ.symm
  let G : Finset (ℕ × DyadicRect d) :=
    F₁.image (fun R ↦ (0, R)) ∪ G₂.image (fun q ↦ (q.1 + 1, q.2))
  have hG_img : G.image ρ = F₁.image (fun R ↦ e (.inl R)) ∪ F₂.image (fun R ↦ e (.inr R)) := by
    ext Q; simp only [G, G₂, mem_image, mem_union, Prod.exists]
    constructor
    · rintro ⟨n, R, (⟨R₁, hR₁, h1⟩ | ⟨k, R₂, ⟨R₃, hR₃, hρ⟩, h2⟩), rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        exact Or.inl ⟨R₁, hR₁, rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        refine Or.inr ⟨R₃, hR₃, ?_⟩
        dsimp [e, binarySplitEquiv]; rw [hρ]
    · rintro (⟨R₁, hR₁, rfl⟩ | ⟨R₃, hR₃, rfl⟩)
      · exact ⟨0, R₁, Or.inl ⟨R₁, hR₁, rfl⟩, rfl⟩
      · exact ⟨(ρ.symm R₃).1 + 1, (ρ.symm R₃).2,
          Or.inr ⟨(ρ.symm R₃).1, (ρ.symm R₃).2, ⟨R₃, hR₃, rfl⟩, rfl⟩, rfl⟩
  have hρG := dyadicSquarePow_selfReproEquiv hd hp hp2 G w
  have hρG₂ := dyadicSquarePow_selfReproEquiv hd hp hp2 G₂ (fun R ↦ w (e (.inr R)))
  have hG₂_img : G₂.image ρ = F₂ := by
    ext R; simp only [G₂, mem_image]
    exact ⟨by rintro ⟨q, ⟨R', hR', rfl⟩, rfl⟩; simpa using hR',
      fun hR ↦ ⟨ρ.symm R, ⟨R, hR, rfl⟩, by simp⟩⟩
  rw [show G₂.image (selfReproEquiv hd) = F₂ from hG₂_img] at hρG₂
  let sliceG : ℕ → Finset (DyadicRect d) := fun n ↦ (G.filter fun q ↦ q.1 = n).image Prod.snd
  let sliceG₂ : ℕ → Finset (DyadicRect d) := fun n ↦ (G₂.filter fun q ↦ q.1 = n).image Prod.snd
  have hslice0 : sliceG 0 = F₁ := by
    ext R; simp only [sliceG, G, mem_image, mem_filter, mem_union, Prod.exists]
    constructor
    · rintro ⟨n, R', ⟨(⟨R₁, hR₁, h1⟩ | ⟨k, R₂, _, h2⟩), rfl⟩, rfl⟩
      · obtain ⟨_, rfl⟩ := Prod.mk.inj h1; exact hR₁
      · exfalso; have := (Prod.mk.inj h2).1; omega
    · intro hR; exact ⟨0, R, ⟨Or.inl ⟨R, hR, rfl⟩, rfl⟩, rfl⟩
  have hslice_succ : ∀ k : ℕ, sliceG (k + 1) = sliceG₂ k := fun k ↦ by
    ext R; simp only [sliceG, sliceG₂, G, mem_image, mem_filter, mem_union, Prod.exists]
    constructor
    · rintro ⟨n, R', ⟨(⟨R₁, _, h1⟩ | ⟨j, R₂, hG₂, h2⟩), hn⟩, rfl⟩
      · exfalso; have := (Prod.mk.inj h1).1; omega
      · obtain ⟨hj, rfl⟩ := Prod.mk.inj h2
        have hjk : j = k := by omega
        exact ⟨j, R₂, ⟨hG₂, hjk⟩, rfl⟩
    · rintro ⟨j, R₂, ⟨hG₂, rfl⟩, rfl⟩
      exact ⟨j + 1, R₂, ⟨Or.inr ⟨j, R₂, hG₂, rfl⟩, rfl⟩, rfl⟩
  have hsum_eq : ∑ n ∈ G.image Prod.fst, dyadicSquarePow p (sliceG n) (fun R ↦ w (ρ (n, R))) =
      dyadicSquarePow p F₁ (fun R ↦ w (e (.inl R))) +
        ∑ k ∈ G₂.image Prod.fst,
          dyadicSquarePow p (sliceG₂ k) (fun R ↦ w (e (.inr (ρ (k, R))))) := by
    have hsplit_sum : ∑ n ∈ G.image Prod.fst, dyadicSquarePow p (sliceG n) (fun R ↦ w (ρ (n, R))) =
        dyadicSquarePow p (sliceG 0) (fun R ↦ w (ρ (0, R))) +
          ∑ n ∈ (G.image Prod.fst).filter (fun n ↦ 0 < n),
            dyadicSquarePow p (sliceG n) (fun R ↦ w (ρ (n, R))) := by
      rw [← sum_filter_add_sum_filter_not (G.image Prod.fst) (fun n ↦ n = 0)]
      have hfpos : (G.image Prod.fst).filter (fun n ↦ ¬ n = 0) =
          (G.image Prod.fst).filter (fun n ↦ 0 < n) := filter_congr fun n _ ↦ by omega
      rw [hfpos]; congr 1
      by_cases h0 : 0 ∈ G.image Prod.fst
      · have hf0 : (G.image Prod.fst).filter (fun n ↦ n = 0) = {0} := by
          ext n; simp only [mem_filter, mem_singleton]
          exact ⟨fun h ↦ h.2, fun h ↦ by subst h; exact ⟨h0, rfl⟩⟩
        rw [hf0, sum_singleton]
      · have hf0 : (G.image Prod.fst).filter (fun n ↦ n = 0) = ∅ := by
          ext n; simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro hn heq; exact h0 (heq ▸ hn)
        have hF₁_empty : F₁ = ∅ := by
          ext R; simp only [notMem_empty, iff_false]
          intro hR
          exact h0 (mem_image.mpr ⟨(0, R), mem_union_left _ (mem_image.mpr ⟨R, hR, rfl⟩), rfl⟩)
        rw [hf0, sum_empty, hslice0, hF₁_empty, dyadicSquarePow_empty hp]
    rw [hsplit_sum, hslice0]
    congr 1
    have hpos_img : (G.image Prod.fst).filter (fun n ↦ 0 < n) =
        (G₂.image Prod.fst).image (fun k ↦ k + 1) := by
      ext n; simp only [mem_filter, mem_image, G, mem_union, Prod.exists]
      constructor
      · rintro ⟨⟨a, R, (⟨R₁, _, h1⟩ | ⟨k, R₂, hG₂, h2⟩), rfl⟩, hn⟩
        · exfalso; have := (Prod.mk.inj h1).1; omega
        · obtain ⟨rfl, _⟩ := Prod.mk.inj h2
          exact ⟨k, ⟨k, R₂, hG₂, rfl⟩, rfl⟩
      · rintro ⟨k, ⟨a, R₂, hG₂, rfl⟩, rfl⟩
        exact ⟨⟨a + 1, R₂, Or.inr ⟨a, R₂, hG₂, rfl⟩, rfl⟩, Nat.succ_pos a⟩
    rw [hpos_img, sum_image (fun a _ b _ h ↦ by omega)]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [hslice_succ k]
    refine dyadicSquarePow_congr p (sliceG₂ k) fun R _ ↦ ?_
    have he_eq : e (.inr (ρ (k, R))) = ρ (k + 1, R) := by
      dsimp only [e, binarySplitEquiv, ρ]; simp
    rw [he_eq]
  rw [hG_img] at hρG
  change (2 : ℝ)⁻¹ * (∑ n ∈ G.image Prod.fst, dyadicSquarePow p (sliceG n) (fun R ↦ w (ρ (n, R)))) ≤
      dyadicSquarePow p _ w ∧ _ at hρG
  change (2 : ℝ)⁻¹ * (∑ k ∈ G₂.image Prod.fst,
        dyadicSquarePow p (sliceG₂ k) (fun R ↦ w (e (.inr (ρ (k, R)))))) ≤
      dyadicSquarePow p F₂ (fun R ↦ w (e (.inr R))) ∧ _ at hρG₂
  rw [hsum_eq] at hρG
  have hF₁_nn : 0 ≤ dyadicSquarePow p F₁ (fun R ↦ w (e (.inl R))) := dyadicSquarePow_nonneg _ _ _
  have hF₂_nn : 0 ≤ dyadicSquarePow p F₂ (fun R ↦ w (e (.inr R))) := dyadicSquarePow_nonneg _ _ _
  constructor <;> linarith

/-- Shift bijection `(ℕ × DyadicRect d) ⊕ ℕ ≃ ℕ × DyadicRect d` absorbing any injection
`ι : ℕ ↪ DyadicRect d`. -/
noncomputable def shiftInjEquiv {d : ℕ} (ι : ℕ ↪ DyadicRect d) :
    (ℕ × DyadicRect d) ⊕ ℕ ≃ ℕ × DyadicRect d := by
  classical
  exact
    { toFun := fun s ↦
        match s with
        | .inl (k, R) => if R ∈ Set.range ι then (k + 1, R) else (k, R)
        | .inr n => (0, ι n)
      invFun := fun p ↦
        match p.1 with
        | 0 => if h : p.2 ∈ Set.range ι then .inr (Classical.choose h) else .inl (0, p.2)
        | k + 1 => if p.2 ∈ Set.range ι then .inl (k, p.2) else .inl (k + 1, p.2)
      left_inv := fun s ↦ by
        cases s with
        | inl p =>
          rcases p with ⟨k, R⟩
          dsimp only
          by_cases hR : R ∈ Set.range ι
          · simp [hR]
          · cases k <;> simp [hR]
        | inr n =>
          have hmem : ι n ∈ Set.range ι := ⟨n, rfl⟩
          dsimp only; simp only [hmem, ↓reduceDIte]
          congr 1; exact ι.injective (Classical.choose_spec hmem)
      right_inv := fun p ↦ by
        rcases p with ⟨n, R⟩
        cases n with
        | zero =>
          dsimp only
          by_cases hR : R ∈ Set.range ι
          · simp only [hR, ↓reduceDIte]; exact Prod.ext rfl (Classical.choose_spec hR)
          · simp [hR]
        | succ k =>
          dsimp only
          by_cases hR : R ∈ Set.range ι <;> simp [hR] }

/-- Combinatorial absorption bijection `DyadicRect d ⊕ ℕ ≃ DyadicRect d` associated with any
injection `ι : ℕ ↪ DyadicRect d` (`1 ≤ d`). -/
noncomputable def absorbEquiv {d : ℕ} (hd : 1 ≤ d) (ι : ℕ ↪ DyadicRect d) :
    DyadicRect d ⊕ ℕ ≃ DyadicRect d :=
  ((selfReproEquiv hd).symm.sumCongr (Equiv.refl ℕ)).trans
    ((shiftInjEquiv ι).trans (selfReproEquiv hd))

/-- Constant-16 equivalence for `absorbEquiv`:
`dyadicSquarePow p F + dyadicSquarePow p (B.image ι) ≍
  dyadicSquarePow p (image absorbEquiv (F ⊕ B))`.
-/
theorem dyadicSquarePow_absorbEquiv {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2)
    (ι : ℕ ↪ DyadicRect d) (F : Finset (DyadicRect d)) (B : Finset ℕ) (w : DyadicRect d → ℝ) :
    (12 : ℝ)⁻¹ * (dyadicSquarePow p F (fun R ↦ w (absorbEquiv hd ι (.inl R))) +
        dyadicSquarePow p (B.image ι)
          (fun Q ↦ w (absorbEquiv hd ι (.inr (Function.invFun ι Q))))) ≤
      dyadicSquarePow p (F.image (fun R ↦ absorbEquiv hd ι (.inl R)) ∪
        B.image (fun n ↦ absorbEquiv hd ι (.inr n))) w ∧
    dyadicSquarePow p (F.image (fun R ↦ absorbEquiv hd ι (.inl R)) ∪
        B.image (fun n ↦ absorbEquiv hd ι (.inr n))) w ≤
      12 * (dyadicSquarePow p F (fun R ↦ w (absorbEquiv hd ι (.inl R))) +
        dyadicSquarePow p (B.image ι)
          (fun Q ↦ w (absorbEquiv hd ι (.inr (Function.invFun ι Q))))) := by
  classical
  let e := absorbEquiv hd ι
  change (12 : ℝ)⁻¹ * (dyadicSquarePow p F (fun R ↦ w (e (.inl R))) +
        dyadicSquarePow p (B.image ι) (fun Q ↦ w (e (.inr (Function.invFun ι Q))))) ≤
      dyadicSquarePow p (F.image (fun R ↦ e (.inl R)) ∪ B.image (fun n ↦ e (.inr n))) w ∧
    dyadicSquarePow p (F.image (fun R ↦ e (.inl R)) ∪ B.image (fun n ↦ e (.inr n))) w ≤
      12 * (dyadicSquarePow p F (fun R ↦ w (e (.inl R))) +
        dyadicSquarePow p (B.image ι) (fun Q ↦ w (e (.inr (Function.invFun ι Q)))))
  let ρ := selfReproEquiv hd
  let ψ := shiftInjEquiv ι
  let A : Finset (ℕ × DyadicRect d) := F.image ρ.symm
  let G : Finset (ℕ × DyadicRect d) := A.image (fun p ↦ ψ (.inl p)) ∪ B.image (fun n ↦ ψ (.inr n))
  have hG_img : G.image ρ = F.image (fun R ↦ e (.inl R)) ∪ B.image (fun n ↦ e (.inr n)) := by
    ext Q; simp only [G, A, mem_image, mem_union]
    constructor
    · rintro ⟨q, (⟨p, ⟨R, hR, rfl⟩, rfl⟩ | ⟨n, hn, rfl⟩), rfl⟩
      · exact Or.inl ⟨R, hR, rfl⟩
      · exact Or.inr ⟨n, hn, rfl⟩
    · rintro (⟨R, hR, rfl⟩ | ⟨n, hn, rfl⟩)
      · exact ⟨ψ (.inl (ρ.symm R)), Or.inl ⟨ρ.symm R, ⟨R, hR, rfl⟩, rfl⟩, rfl⟩
      · exact ⟨ψ (.inr n), Or.inr ⟨n, hn, rfl⟩, rfl⟩
  have hA_img : A.image ρ = F := by
    ext R; simp only [A, mem_image]
    exact ⟨by rintro ⟨q, ⟨R', hR', rfl⟩, rfl⟩; simpa using hR',
      fun hR ↦ ⟨ρ.symm R, ⟨R, hR, rfl⟩, by simp⟩⟩
  let wB : DyadicRect d → ℝ := fun Q ↦ w (e (.inr (Function.invFun ι Q)))
  have hwB : ∀ n : ℕ, wB (ι n) = w (ρ (0, ι n)) := fun n ↦ by
    dsimp only [wB]; rw [Function.leftInverse_invFun ι.injective n]; rfl
  let slA : ℕ → Finset (DyadicRect d) := fun k ↦ (A.filter fun q ↦ q.1 = k).image Prod.snd
  let slG : ℕ → Finset (DyadicRect d) := fun k ↦ (G.filter fun q ↦ q.1 = k).image Prod.snd
  let slA_in : ℕ → Finset (DyadicRect d) := fun k ↦ (slA k).filter fun R ↦ R ∈ Set.range ι
  let slA_out : ℕ → Finset (DyadicRect d) := fun k ↦ (slA k).filter fun R ↦ R ∉ Set.range ι
  have hψ_inl_in : ∀ k R, R ∈ Set.range ι → ψ (.inl (k, R)) = (k + 1, R) := fun k R h ↦ by
    dsimp [ψ, shiftInjEquiv]; simp [h]
  have hψ_inl_out : ∀ k R, R ∉ Set.range ι → ψ (.inl (k, R)) = (k, R) := fun k R h ↦ by
    dsimp [ψ, shiftInjEquiv]; simp [h]
  have hψ_inr : ∀ n, ψ (.inr n) = (0, ι n) := fun _ ↦ rfl
  have hslG_0 : slG 0 = slA_out 0 ∪ B.image ι := by
    ext R; simp only [slG, slA_out, slA, G, mem_image, mem_filter, mem_union, Prod.exists]
    constructor
    · rintro ⟨n, R', ⟨(⟨k, Q, hA, hψ⟩ | ⟨m, hm, hψ⟩), rfl⟩, rfl⟩
      · by_cases hQ : Q ∈ Set.range ι
        · rw [hψ_inl_in k Q hQ] at hψ; exfalso; have := (Prod.mk.inj hψ).1; omega
        · rw [hψ_inl_out k Q hQ] at hψ; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hψ
          exact Or.inl ⟨⟨0, Q, ⟨hA, rfl⟩, rfl⟩, hQ⟩
      · rw [hψ_inr] at hψ; obtain ⟨_, rfl⟩ := Prod.mk.inj hψ
        exact Or.inr ⟨m, hm, rfl⟩
    · rintro (⟨⟨k, Q, ⟨hA, rfl⟩, rfl⟩, hQ⟩ | ⟨m, hm, rfl⟩)
      · exact ⟨0, Q, ⟨Or.inl ⟨0, Q, hA, hψ_inl_out 0 Q hQ⟩, rfl⟩, rfl⟩
      · exact ⟨0, ι m, ⟨Or.inr ⟨m, hm, rfl⟩, rfl⟩, rfl⟩
  have hslG_succ : ∀ k : ℕ, slG (k + 1) = slA_out (k + 1) ∪ slA_in k := fun k ↦ by
    ext R; simp only [slG, slA_out, slA_in, slA, G, mem_image, mem_filter, mem_union, Prod.exists]
    constructor
    · rintro ⟨n, R', ⟨(⟨j, Q, hA, hψ⟩ | ⟨m, _, hψ⟩), rfl⟩, rfl⟩
      · by_cases hQ : Q ∈ Set.range ι
        · rw [hψ_inl_in j Q hQ] at hψ; obtain ⟨hj, rfl⟩ := Prod.mk.inj hψ
          have hjk : j = k := by omega
          exact Or.inr ⟨⟨j, Q, ⟨hA, hjk⟩, rfl⟩, hQ⟩
        · rw [hψ_inl_out j Q hQ] at hψ; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hψ
          exact Or.inl ⟨⟨k + 1, Q, ⟨hA, rfl⟩, rfl⟩, hQ⟩
      · rw [hψ_inr] at hψ; exfalso; have := (Prod.mk.inj hψ).1; omega
    · rintro (⟨⟨j, Q, ⟨hA, hj⟩, rfl⟩, hQ⟩ | ⟨⟨j, Q, ⟨hA, hj⟩, rfl⟩, hQ⟩)
      · exact ⟨k + 1, Q, ⟨Or.inl ⟨k + 1, Q, hj ▸ hA, hψ_inl_out (k + 1) Q hQ⟩, rfl⟩, rfl⟩
      · exact ⟨k + 1, Q, ⟨Or.inl ⟨k, Q, hj ▸ hA, hψ_inl_in k Q hQ⟩, rfl⟩, rfl⟩
  let K : ℕ := (A.image Prod.fst ∪ G.image Prod.fst).sup id + 1
  have hsum_range : ∀ (H : Finset (ℕ × DyadicRect d)) (wH : ℕ → DyadicRect d → ℝ),
      (∀ p ∈ H, p.1 < K) →
      ∑ k ∈ H.image Prod.fst,
          dyadicSquarePow p ((H.filter fun q ↦ q.1 = k).image Prod.snd) (wH k) =
        ∑ k ∈ range K,
          dyadicSquarePow p ((H.filter fun q ↦ q.1 = k).image Prod.snd) (wH k) := by
    intro H wH hlt
    refine sum_subset (fun k hk ↦ ?_) fun k _ hk_not ↦ ?_
    · obtain ⟨q, hq, rfl⟩ := mem_image.mp hk
      exact mem_range.mpr (hlt q hq)
    · have hemp : (H.filter fun q ↦ q.1 = k).image Prod.snd = ∅ := by
        ext R; simp only [mem_image, mem_filter, notMem_empty, iff_false, not_exists, not_and]
        rintro q ⟨hq, rfl⟩ _; exact hk_not (mem_image.mpr ⟨q, hq, rfl⟩)
      rw [hemp, dyadicSquarePow_empty hp]
  have hA_lt : ∀ p ∈ A, p.1 < K := fun p hp ↦
    Nat.lt_succ_of_le (le_sup (f := id) (mem_union_left _ (mem_image_of_mem Prod.fst hp)))
  have hG_lt : ∀ p ∈ G, p.1 < K := fun p hp ↦
    Nat.lt_succ_of_le (le_sup (f := id) (mem_union_right _ (mem_image_of_mem Prod.fst hp)))
  have hA_K_empty : slA K = ∅ := by
    ext R; simp only [slA, mem_image, mem_filter, notMem_empty, iff_false, not_exists, not_and]
    rintro q ⟨hq, hqK⟩ _; have := hA_lt q hq; omega
  have hG_K_empty : slG K = ∅ := by
    ext R; simp only [slG, mem_image, mem_filter, notMem_empty, iff_false, not_exists, not_and]
    rintro q ⟨hq, hqK⟩ _; have := hG_lt q hq; omega
  have hw_out : ∀ k R, R ∈ slA_out k → w (e (.inl (ρ (k, R)))) = w (ρ (k, R)) := fun k R hR ↦ by
    have hnot : R ∉ Set.range ι := (mem_filter.mp hR).2
    dsimp only [e, absorbEquiv, ρ]; simp only [Equiv.trans_apply, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.symm_apply_apply]
    rw [hψ_inl_out k R hnot]
  have hw_in : ∀ k R, R ∈ slA_in k → w (e (.inl (ρ (k, R)))) = w (ρ (k + 1, R)) := fun k R hR ↦ by
    have hin : R ∈ Set.range ι := (mem_filter.mp hR).2
    dsimp only [e, absorbEquiv, ρ]; simp only [Equiv.trans_apply, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.symm_apply_apply]
    rw [hψ_inl_in k R hin]
  have hSG_le : ∑ k ∈ range K, dyadicSquarePow p (slG k) (fun R ↦ w (ρ (k, R))) ≤
      dyadicSquarePow p (B.image ι) wB +
        2 * ∑ k ∈ range K, dyadicSquarePow p (slA k) (fun R ↦ w (e (.inl (ρ (k, R))))) := by
    have h0_le : dyadicSquarePow p (slG 0) (fun R ↦ w (ρ (0, R))) ≤
        dyadicSquarePow p (slA_out 0) (fun R ↦ w (e (.inl (ρ (0, R))))) +
          dyadicSquarePow p (B.image ι) wB := by
      rw [hslG_0]
      refine (dyadicSquarePow_union_le hp hp2 _ _ _).trans_eq ?_
      congr 1
      · exact dyadicSquarePow_congr p _ fun R hR ↦ by rw [hw_out 0 R hR]
      · exact dyadicSquarePow_congr p _ fun Q hQ ↦ by
          obtain ⟨n, _, rfl⟩ := mem_image.mp hQ; rw [hwB n]
    have hsucc_le : ∀ k : ℕ, dyadicSquarePow p (slG (k + 1)) (fun R ↦ w (ρ (k + 1, R))) ≤
        dyadicSquarePow p (slA_out (k + 1)) (fun R ↦ w (e (.inl (ρ (k + 1, R))))) +
          dyadicSquarePow p (slA_in k) (fun R ↦ w (e (.inl (ρ (k, R))))) := fun k ↦ by
      rw [hslG_succ k]
      refine (dyadicSquarePow_union_le hp hp2 _ _ _).trans_eq ?_
      congr 1
      · exact dyadicSquarePow_congr p _ fun R hR ↦ by rw [hw_out (k + 1) R hR]
      · exact dyadicSquarePow_congr p _ fun R hR ↦ by rw [hw_in k R hR]
    have hK_pos : 0 < K := Nat.succ_pos _
    have hsplit_range : ∀ f : ℕ → ℝ, ∑ k ∈ range K, f k = f 0 + ∑ k ∈ range (K - 1), f (k + 1) := by
      intro f
      have hK1 : K = (K - 1) + 1 := (Nat.sub_add_cancel hK_pos).symm
      conv_lhs => rw [hK1, sum_range_succ']
      ring
    rw [hsplit_range (fun k ↦ dyadicSquarePow p (slG k) (fun R ↦ w (ρ (k, R))))]
    have h1 := add_le_add h0_le (sum_le_sum fun k (_ : k ∈ range (K - 1)) ↦ hsucc_le k)
    rw [sum_add_distrib] at h1
    have hout_le : ∀ k : ℕ,
        dyadicSquarePow p (slA_out k) (fun R ↦ w (e (.inl (ρ (k, R))))) ≤
          dyadicSquarePow p (slA k) (fun R ↦ w (e (.inl (ρ (k, R))))) := fun k ↦
      dyadicSquarePow_mono_subset hp (filter_subset _ _) _
    have hin_le : ∀ k : ℕ,
        dyadicSquarePow p (slA_in k) (fun R ↦ w (e (.inl (ρ (k, R))))) ≤
          dyadicSquarePow p (slA k) (fun R ↦ w (e (.inl (ρ (k, R))))) := fun k ↦
      dyadicSquarePow_mono_subset hp (filter_subset _ _) _
    have hout_sum : dyadicSquarePow p (slA_out 0) (fun R ↦ w (e (.inl (ρ (0, R))))) +
        ∑ k ∈ range (K - 1),
          dyadicSquarePow p (slA_out (k + 1)) (fun R ↦ w (e (.inl (ρ (k + 1, R))))) ≤
        ∑ k ∈ range K, dyadicSquarePow p (slA k) (fun R ↦ w (e (.inl (ρ (k, R))))) := by
      rw [hsplit_range (fun k ↦ dyadicSquarePow p (slA k) (fun R ↦ w (e (.inl (ρ (k, R))))))]
      exact add_le_add (hout_le 0) (sum_le_sum fun k _ ↦ hout_le (k + 1))
    have hin_sum : ∑ k ∈ range (K - 1),
          dyadicSquarePow p (slA_in k) (fun R ↦ w (e (.inl (ρ (k, R))))) ≤
        ∑ k ∈ range K, dyadicSquarePow p (slA k) (fun R ↦ w (e (.inl (ρ (k, R))))) := by
      refine (sum_le_sum fun k _ ↦ hin_le k).trans ?_
      exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le K 1))
        fun k _ _ ↦ dyadicSquarePow_nonneg _ _ _
    linarith
  have hSA_le : dyadicSquarePow p (B.image ι) wB +
        ∑ k ∈ range K, dyadicSquarePow p (slA k) (fun R ↦ w (e (.inl (ρ (k, R))))) ≤
      3 * ∑ k ∈ range K, dyadicSquarePow p (slG k) (fun R ↦ w (ρ (k, R))) := by
    have hK_pos : 0 < K := Nat.succ_pos _
    have hB_le : dyadicSquarePow p (B.image ι) wB ≤
        ∑ k ∈ range K, dyadicSquarePow p (slG k) (fun R ↦ w (ρ (k, R))) := by
      calc dyadicSquarePow p (B.image ι) wB
          = dyadicSquarePow p (B.image ι) (fun R ↦ w (ρ (0, R))) :=
            dyadicSquarePow_congr p _ fun Q hQ ↦ by
              obtain ⟨n, _, rfl⟩ := mem_image.mp hQ; rw [hwB n]
        _ ≤ dyadicSquarePow p (slG 0) (fun R ↦ w (ρ (0, R))) := by
            rw [hslG_0]; exact dyadicSquarePow_mono_subset hp subset_union_right _
        _ ≤ ∑ k ∈ range K, dyadicSquarePow p (slG k) (fun R ↦ w (ρ (k, R))) :=
            single_le_sum (f := fun k ↦ dyadicSquarePow p (slG k) (fun R ↦ w (ρ (k, R))))
              (fun k _ ↦ dyadicSquarePow_nonneg _ _ _) (mem_range.mpr hK_pos)
    have hAk_le : ∀ k : ℕ,
        dyadicSquarePow p (slA k) (fun R ↦ w (e (.inl (ρ (k, R))))) ≤
          dyadicSquarePow p (slG k) (fun R ↦ w (ρ (k, R))) +
            dyadicSquarePow p (slG (k + 1)) (fun R ↦ w (ρ (k + 1, R))) := fun k ↦ by
      have hunion : slA k = slA_out k ∪ slA_in k := by
        rw [union_comm]
        exact (filter_union_filter_not_eq (fun R ↦ R ∈ Set.range ι) (slA k)).symm
      have h1 : dyadicSquarePow p (slA_out k) (fun R ↦ w (e (.inl (ρ (k, R))))) ≤
          dyadicSquarePow p (slG k) (fun R ↦ w (ρ (k, R))) := by
        rw [dyadicSquarePow_congr p _ fun R hR ↦ by rw [hw_out k R hR]]
        cases k with
        | zero => rw [hslG_0]; exact dyadicSquarePow_mono_subset hp subset_union_left _
        | succ j => rw [hslG_succ j]; exact dyadicSquarePow_mono_subset hp subset_union_left _
      have h2 : dyadicSquarePow p (slA_in k) (fun R ↦ w (e (.inl (ρ (k, R))))) ≤
          dyadicSquarePow p (slG (k + 1)) (fun R ↦ w (ρ (k + 1, R))) := by
        rw [dyadicSquarePow_congr p _ fun R hR ↦ by rw [hw_in k R hR], hslG_succ k]
        exact dyadicSquarePow_mono_subset hp subset_union_right _
      rw [hunion]; exact (dyadicSquarePow_union_le hp hp2 _ _ _).trans (add_le_add h1 h2)
    have hshift : ∑ k ∈ range K, dyadicSquarePow p (slG (k + 1)) (fun R ↦ w (ρ (k + 1, R))) ≤
        ∑ k ∈ range K, dyadicSquarePow p (slG k) (fun R ↦ w (ρ (k, R))) := by
      have h1 : ∑ k ∈ range K, dyadicSquarePow p (slG (k + 1)) (fun R ↦ w (ρ (k + 1, R))) =
          ∑ k ∈ range (K + 1), dyadicSquarePow p (slG k) (fun R ↦ w (ρ (k, R))) -
            dyadicSquarePow p (slG 0) (fun R ↦ w (ρ (0, R))) := by
        have hsucc := sum_range_succ' (fun k ↦ dyadicSquarePow p (slG k) (fun R ↦ w (ρ (k, R)))) K
        linarith
      rw [h1, sum_range_succ, hG_K_empty, dyadicSquarePow_empty hp, add_zero]
      linarith [dyadicSquarePow_nonneg p (slG 0) (fun R ↦ w (ρ (0, R)))]
    have hAsum : ∑ k ∈ range K, dyadicSquarePow p (slA k) (fun R ↦ w (e (.inl (ρ (k, R))))) ≤
        2 * ∑ k ∈ range K, dyadicSquarePow p (slG k) (fun R ↦ w (ρ (k, R))) := by
      have h := sum_le_sum fun k (_ : k ∈ range K) ↦ hAk_le k
      rw [sum_add_distrib] at h; linarith
    linarith
  have hρA := dyadicSquarePow_selfReproEquiv hd hp hp2 A (fun R ↦ w (e (.inl R)))
  have hρG := dyadicSquarePow_selfReproEquiv hd hp hp2 G w
  rw [show A.image (selfReproEquiv hd) = F from hA_img] at hρA
  rw [show G.image (selfReproEquiv hd) =
    F.image (fun R ↦ e (.inl R)) ∪ B.image (fun n ↦ e (.inr n)) from hG_img] at hρG
  change (2 : ℝ)⁻¹ * (∑ k ∈ A.image Prod.fst,
        dyadicSquarePow p (slA k) (fun R ↦ w (e (.inl (ρ (k, R)))))) ≤
      dyadicSquarePow p F (fun R ↦ w (e (.inl R))) ∧ _ at hρA
  change (2 : ℝ)⁻¹ * (∑ k ∈ G.image Prod.fst,
        dyadicSquarePow p (slG k) (fun R ↦ w (ρ (k, R)))) ≤
      dyadicSquarePow p _ w ∧ _ at hρG
  rw [hsum_range A (fun k R ↦ w (e (.inl (ρ (k, R))))) hA_lt] at hρA
  rw [hsum_range G (fun k R ↦ w (ρ (k, R))) hG_lt] at hρG
  have hB_nn : 0 ≤ dyadicSquarePow p (B.image ι) wB := dyadicSquarePow_nonneg _ _ _
  have hF_nn : 0 ≤ dyadicSquarePow p F (fun R ↦ w (e (.inl R))) := dyadicSquarePow_nonneg _ _ _
  constructor <;> linarith


end PolydiscHardy

end
