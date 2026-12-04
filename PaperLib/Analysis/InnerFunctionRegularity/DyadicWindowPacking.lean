module

public import PaperLib.Analysis.InnerFunctionRegularity.GarnettPacking

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Dyadic Carleson Packing Over Angular Intervals and Windows

Lifts the local dyadic Carleson packing bound `Complex.garnettPacking_width_sum_le` to global sums
over all oscillation-heavy and transition boxes (`Complex.garnettPacking_global_width_sum_le`),
localized sums meeting a short angular interval (`Complex.garnettPacking_interval_width_sum_le`),
and a three-shift angular-period reduction for points inside a Carleson window
(`Complex.mem_diskCarlesonWindow_angle_cases`) under standard Lean axioms.

## Main declarations

- `Complex.garnettPacking_global_width_sum_le`
- `Complex.garnettPacking_interval_width_sum_le`
- `Complex.mem_diskCarlesonWindow_angle_cases`
-/

public section

namespace Complex

open Function Metric Real Set

private noncomputable abbrev pcirc (r θ : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

private lemma norm_pcirc {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖pcirc r θ‖ = r := by
  rw [pcirc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private def ancestorAt (q : GarnettDyadicBox) (d : ℕ) (hd : d ≤ q.depth) :
    GarnettDyadicBox where
  depth := d
  idx := q.idx / 2 ^ (q.depth - d)
  idx_lt := by
    have hpow : 2 ^ q.depth = 2 ^ d * 2 ^ (q.depth - d) := by
      rw [← pow_add, Nat.add_sub_cancel' hd]
    have hlt := q.idx_lt
    rw [hpow, ← mul_assoc] at hlt
    exact Nat.div_lt_of_lt_mul (by linarith)

private lemma ancestorAt_depth {q : GarnettDyadicBox} {d : ℕ} (hd : d ≤ q.depth) :
    (ancestorAt q d hd).depth = d := rfl

private lemma ancestorAt_contains {q : GarnettDyadicBox} {d : ℕ} (hd : d ≤ q.depth) :
    (ancestorAt q d hd).Contains q :=
  ⟨hd, rfl⟩

private lemma finset_sum_biUnion_le {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (g : β → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ s.biUnion t, g x ≤ ∑ a ∈ s, ∑ x ∈ t a, g x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert has]
      have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := g)
      have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, g x := Finset.sum_nonneg fun x _ ↦ hg x
      linarith

private lemma cPack_nonneg {f : ℂ → ℂ} {ε C_pack : ℝ}
    (hpack : ∀ (a : GarnettDyadicBox) (F : Finset GarnettDyadicBox),
      (∀ b ∈ F, a.Contains b ∧ (garnettDyadicOsc f ε b ∨ isGarnettTransBox f ε b)) →
      ∑ b ∈ F, b.width ≤ C_pack * a.width) :
    0 ≤ C_pack := by
  let a₀ : GarnettDyadicBox := ⟨0, 0, by norm_num⟩
  have h0 := hpack a₀ ∅ fun _ hx ↦ by simp at hx
  simp only [Finset.sum_empty] at h0
  exact nonneg_of_mul_nonneg_left h0 a₀.width_pos

/-- **Global dyadic Carleson packing sum**: summing `q.width` over any finite collection of
oscillation-heavy or transition dyadic boxes is bounded by `2 * π * C_pack`. -/
theorem garnettPacking_global_width_sum_le {f : ℂ → ℂ} {ε C_pack : ℝ}
    (hpack : ∀ (a : GarnettDyadicBox) (F : Finset GarnettDyadicBox),
      (∀ b ∈ F, a.Contains b ∧ (garnettDyadicOsc f ε b ∨ isGarnettTransBox f ε b)) →
      ∑ b ∈ F, b.width ≤ C_pack * a.width)
    (Q : Finset GarnettDyadicBox)
    (hQ : ∀ q ∈ Q, garnettDyadicOsc f ε q ∨ isGarnettTransBox f ε q) :
    ∑ q ∈ Q, q.width ≤ C_pack * (2 * Real.pi) := by
  let roots : Finset GarnettDyadicBox :=
    Finset.univ.image fun k : Fin 32 ↦ ⟨0, k.1, by rw [pow_zero, mul_one]; exact k.2⟩
  have hQ_sub : Q ⊆ roots.biUnion fun a ↦ Q.filter fun q ↦ a.Contains q := fun q hq ↦ by
    let a := ancestorAt q 0 (Nat.zero_le _)
    have ha_idx : a.idx < 32 := by
      have hlt := a.idx_lt
      rw [ancestorAt_depth, pow_zero, mul_one] at hlt
      exact hlt
    have ha_root : a ∈ roots :=
      Finset.mem_image.mpr ⟨⟨a.idx, ha_idx⟩, Finset.mem_univ _, GarnettDyadicBox.ext rfl rfl⟩
    exact Finset.mem_biUnion.mpr ⟨a, ha_root, Finset.mem_filter.mpr ⟨hq, ancestorAt_contains _⟩⟩
  have hsum_roots : ∑ a ∈ roots, a.width ≤ 2 * Real.pi := by
    have hw : ∀ a ∈ roots, a.width = 2 * Real.pi / 32 := fun a ha ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
      rw [GarnettDyadicBox.width_def]; norm_num
    calc ∑ a ∈ roots, a.width = ∑ _a ∈ roots, (2 * Real.pi / 32) := Finset.sum_congr rfl hw
      _ = (roots.card : ℝ) * (2 * Real.pi / 32) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 32 * (2 * Real.pi / 32) := by
          gcongr
          exact_mod_cast (Finset.card_image_le.trans (by simp) : roots.card ≤ 32)
      _ = 2 * Real.pi := by ring
  have hC_nn : 0 ≤ C_pack := cPack_nonneg hpack
  calc ∑ q ∈ Q, q.width
      ≤ ∑ q ∈ roots.biUnion (fun a ↦ Q.filter fun q ↦ a.Contains q), q.width :=
        Finset.sum_le_sum_of_subset_of_nonneg hQ_sub fun _ _ _ ↦ GarnettDyadicBox.width_pos _ |>.le
    _ ≤ ∑ a ∈ roots, ∑ q ∈ Q.filter (fun q ↦ a.Contains q), q.width :=
        finset_sum_biUnion_le _ _ _ fun _ ↦ GarnettDyadicBox.width_pos _ |>.le
    _ ≤ ∑ a ∈ roots, C_pack * a.width := Finset.sum_le_sum fun a _ ↦
        hpack a (Q.filter fun q ↦ a.Contains q) fun q hq ↦
          ⟨(Finset.mem_filter.mp hq).2, hQ q (Finset.mem_filter.mp hq).1⟩
    _ = C_pack * ∑ a ∈ roots, a.width := (Finset.mul_sum _ _ _).symm
    _ ≤ C_pack * (2 * Real.pi) := mul_le_mul_of_nonneg_left hsum_roots hC_nn

/-- **Localized interval dyadic Carleson packing sum**: for an interval `[a, a + h]` of length
`0 < h < π / 32`, summing `q.width` over oscillation-heavy or transition boxes `q` with
`q.width ≤ 2 * h` that meet `[a, a + h]` is at most `8 * C_pack * h`. -/
theorem garnettPacking_interval_width_sum_le {f : ℂ → ℂ} {ε C_pack h a : ℝ}
    (hh0 : 0 < h) (hh_lt : h < Real.pi / 32)
    (hpack : ∀ (a : GarnettDyadicBox) (F : Finset GarnettDyadicBox),
      (∀ b ∈ F, a.Contains b ∧ (garnettDyadicOsc f ε b ∨ isGarnettTransBox f ε b)) →
      ∑ b ∈ F, b.width ≤ C_pack * a.width)
    (Q : Finset GarnettDyadicBox)
    (hQ : ∀ q ∈ Q, (garnettDyadicOsc f ε q ∨ isGarnettTransBox f ε q) ∧
      q.width ≤ 2 * h ∧ (Icc q.angleLeft q.angleRight ∩ Icc a (a + h)).Nonempty) :
    ∑ q ∈ Q, q.width ≤ 8 * C_pack * h := by
  have hex : ∃ d : ℕ, 2 * Real.pi / (32 * (2 : ℝ) ^ d) ≤ 2 * h := by
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.pi / (32 * (2 * h)))
    refine ⟨N, ?_⟩
    have hpow : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
    have h1 : 2 * Real.pi < (N : ℝ) * (32 * (2 * h)) :=
      (div_lt_iff₀ (by positivity : (0 : ℝ) < 32 * (2 * h))).mp hN
    rw [div_le_iff₀ (by positivity)]
    calc 2 * Real.pi ≤ (N : ℝ) * (32 * (2 * h)) := h1.le
      _ ≤ (2 : ℝ) ^ N * (32 * (2 * h)) := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = 2 * h * (32 * (2 : ℝ) ^ N) := by ring
  classical
  let d₁ := Nat.find hex
  have hd₁_pos : 0 < d₁ := by
    by_contra! h0
    have hd0 : d₁ = 0 := by omega
    have hspec := Nat.find_spec hex
    change 2 * Real.pi / (32 * (2 : ℝ) ^ d₁) ≤ 2 * h at hspec
    rw [hd0, pow_zero, mul_one] at hspec
    linarith
  let d_h := d₁ - 1
  set w_h : ℝ := 2 * Real.pi / (32 * (2 : ℝ) ^ d_h)
  have hw_gt : 2 * h < w_h := lt_of_not_ge (Nat.find_min hex (by omega : d_h < d₁))
  have hw_le : w_h ≤ 4 * h := by
    have hspec := Nat.find_spec hex
    have hd_succ : d_h + 1 = d₁ := by omega
    have h2 : w_h = 2 * (2 * Real.pi / (32 * (2 : ℝ) ^ d₁)) := by
      dsimp [w_h]; rw [← hd_succ, pow_succ]; ring
    linarith
  have hw_pos : 0 < w_h := by positivity
  let ancSet : Finset GarnettDyadicBox :=
    (Finset.Icc ⌈a / w_h - 1⌉ ⌊(a + h) / w_h⌋).biUnion fun m ↦
      if hm : 0 ≤ m ∧ m.toNat < 32 * 2 ^ d_h then {⟨d_h, m.toNat, hm.2⟩} else ∅
  have hanc_card : ancSet.card ≤ 2 := by
    refine Finset.card_biUnion_le.trans ?_
    have h1 : ∑ m ∈ Finset.Icc ⌈a / w_h - 1⌉ ⌊(a + h) / w_h⌋,
        (if hm : 0 ≤ m ∧ m.toNat < 32 * 2 ^ d_h then
          ({⟨d_h, m.toNat, hm.2⟩} : Finset GarnettDyadicBox) else ∅).card ≤
        ∑ _m ∈ Finset.Icc ⌈a / w_h - 1⌉ ⌊(a + h) / w_h⌋, 1 :=
      Finset.sum_le_sum fun m _ ↦ by split_ifs <;> simp
    refine h1.trans ?_
    rw [Finset.sum_const, smul_eq_mul, mul_one, Int.card_Icc]
    have hlo : a / w_h - 1 ≤ (⌈a / w_h - 1⌉ : ℝ) := Int.le_ceil _
    have hhi : (⌊(a + h) / w_h⌋ : ℝ) ≤ (a + h) / w_h := Int.floor_le _
    have hhw : h / w_h < 1 / 2 := (div_lt_iff₀ hw_pos).mpr (by linarith)
    have hdiff : (⌊(a + h) / w_h⌋ + 1 - ⌈a / w_h - 1⌉ : ℝ) < 3 := by
      have : (a + h) / w_h - a / w_h = h / w_h := by ring
      linarith
    have hdiffZ : ⌊(a + h) / w_h⌋ + 1 - ⌈a / w_h - 1⌉ < 3 := by exact_mod_cast hdiff
    omega
  have hQ_sub : Q ⊆ ancSet.biUnion fun p ↦ Q.filter fun q ↦ p.Contains q := fun q hq ↦ by
    obtain ⟨_, hqw, θ, hθq, hθa⟩ := hQ q hq
    have hqd : d_h < q.depth := by
      by_contra! hle
      have hpow : (2 : ℝ) ^ q.depth ≤ (2 : ℝ) ^ d_h := pow_le_pow_right₀ one_le_two hle
      have hw_le' : w_h ≤ q.width := by
        rw [GarnettDyadicBox.width_def]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      linarith
    let p := ancestorAt q d_h hqd.le
    have hpc : p.Contains q := ancestorAt_contains hqd.le
    obtain ⟨_, hpl, hpr⟩ := GarnettDyadicBox.contains_iff_angle_subset.mp hpc
    have hp_w : p.width = w_h := by rw [GarnettDyadicBox.width_def, ancestorAt_depth]
    have hp_lo : (p.idx : ℝ) * w_h ≤ θ := by
      rw [← hp_w, ← GarnettDyadicBox.angleLeft_def]; exact hpl.trans hθq.1
    have hp_hi : θ ≤ ((p.idx : ℝ) + 1) * w_h := by
      rw [← hp_w, ← GarnettDyadicBox.angleRight_def]; exact hθq.2.trans hpr
    have hm_lo : a / w_h - 1 ≤ (p.idx : ℝ) := by
      have h1 : a ≤ ((p.idx : ℝ) + 1) * w_h := hθa.1.trans hp_hi
      have hdiv := div_le_div_of_nonneg_right h1 hw_pos.le
      rw [mul_div_cancel_right₀ _ hw_pos.ne'] at hdiv
      linarith
    have hm_hi : (p.idx : ℝ) ≤ (a + h) / w_h := by
      have h1 : (p.idx : ℝ) * w_h ≤ a + h := hp_lo.trans hθa.2
      have hdiv := div_le_div_of_nonneg_right h1 hw_pos.le
      rwa [mul_div_cancel_right₀ _ hw_pos.ne'] at hdiv
    have hp_anc : p ∈ ancSet := by
      refine Finset.mem_biUnion.mpr ⟨(p.idx : ℤ), Finset.mem_Icc.mpr
        ⟨Int.ceil_le.mpr (by exact_mod_cast hm_lo), Int.le_floor.mpr (by exact_mod_cast hm_hi)⟩,
        ?_⟩
      have hm_cond : 0 ≤ (p.idx : ℤ) ∧ (p.idx : ℤ).toNat < 32 * 2 ^ d_h :=
        ⟨Int.natCast_nonneg _, p.idx_lt⟩
      rw [dite_eq_left hm_cond]
      exact Finset.mem_singleton.mpr (GarnettDyadicBox.ext rfl rfl)
    exact Finset.mem_biUnion.mpr ⟨p, hp_anc, Finset.mem_filter.mpr ⟨hq, hpc⟩⟩
  have hC_nn : 0 ≤ C_pack := cPack_nonneg hpack
  have hp_w_le : ∀ p ∈ ancSet, p.width ≤ 4 * h := fun p hp ↦ by
    obtain ⟨m, _, hpm⟩ := Finset.mem_biUnion.mp hp
    split_ifs at hpm with hm
    · obtain rfl := Finset.mem_singleton.mp hpm
      rwa [GarnettDyadicBox.width_def]
    · simp at hpm
  calc ∑ q ∈ Q, q.width
      ≤ ∑ q ∈ ancSet.biUnion (fun p ↦ Q.filter fun q ↦ p.Contains q), q.width :=
        Finset.sum_le_sum_of_subset_of_nonneg hQ_sub fun _ _ _ ↦ GarnettDyadicBox.width_pos _ |>.le
    _ ≤ ∑ p ∈ ancSet, ∑ q ∈ Q.filter (fun q ↦ p.Contains q), q.width :=
        finset_sum_biUnion_le _ _ _ fun _ ↦ GarnettDyadicBox.width_pos _ |>.le
    _ ≤ ∑ p ∈ ancSet, C_pack * p.width := Finset.sum_le_sum fun p _ ↦
        hpack p (Q.filter fun q ↦ p.Contains q) fun q hq ↦
          ⟨(Finset.mem_filter.mp hq).2, (hQ q (Finset.mem_filter.mp hq).1).1⟩
    _ ≤ ∑ _p ∈ ancSet, C_pack * (4 * h) := Finset.sum_le_sum fun p hp ↦
        mul_le_mul_of_nonneg_left (hp_w_le p hp) hC_nn
    _ = (ancSet.card : ℝ) * (C_pack * (4 * h)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (C_pack * (4 * h)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hanc_card) (by positivity)
    _ = 8 * C_pack * h := by ring

/-- **Angular window period-shift reduction**: any polar point `r * exp (θ * I)` (`0 < r`,
`θ ∈ [0, 2π]`) inside `diskCarlesonWindow θ₀ h` (`h < 2π`) has `θ` lying in at least one of the
three $2\pi$-shifted intervals around the reduced base angle `θ₀ - ⌊θ₀ / (2π)⌋ * (2π)`. -/
theorem mem_diskCarlesonWindow_angle_cases {r θ θ₀ h : ℝ}
    (hr : 0 < r) (hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi)) (hh2π : h < 2 * Real.pi)
    (hz : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ diskCarlesonWindow θ₀ h) :
    let θ₀' := θ₀ - (Int.floor (θ₀ / (2 * Real.pi)) : ℝ) * (2 * Real.pi)
    ∃ k ∈ ({-1, 0, 1} : Finset ℤ),
      θ ∈ Icc (θ₀' - (k : ℝ) * (2 * Real.pi)) (θ₀' - (k : ℝ) * (2 * Real.pi) + h) := by
  intro θ₀'
  change pcirc r θ ∈ diskCarlesonWindow θ₀ h at hz
  rcases mem_diskCarlesonWindow_iff.mp hz with ⟨_, φ, hφ, hzeq⟩
  rw [norm_pcirc hr.le] at hzeq
  let n₀ : ℤ := Int.floor (θ₀ / (2 * Real.pi))
  have hn₀_lo : 0 ≤ θ₀' := by
    have h1 : (n₀ : ℝ) ≤ θ₀ / (2 * Real.pi) := Int.floor_le _
    have hmul := mul_le_mul_of_nonneg_right h1 Real.two_pi_pos.le
    rw [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at hmul
    dsimp [θ₀']; linarith
  have hn₀_hi : θ₀' < 2 * Real.pi := by
    have h1 : θ₀ / (2 * Real.pi) < (n₀ : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul := mul_lt_mul_of_pos_right h1 Real.two_pi_pos
    rw [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at hmul
    dsimp [θ₀']; linarith
  let φ' : ℝ := φ - (n₀ : ℝ) * (2 * Real.pi)
  have hφ' : φ' ∈ Icc θ₀' (θ₀' + h) := ⟨by dsimp [φ', θ₀']; linarith [hφ.1],
    by dsimp [φ', θ₀']; linarith [hφ.2]⟩
  have hper : Complex.exp ((-((n₀ : ℝ) * (2 * Real.pi)) : ℝ) * Complex.I) = 1 := by
    rw [show ((-((n₀ : ℝ) * (2 * Real.pi)) : ℝ) : ℂ) * Complex.I =
        ((-n₀ : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I (-n₀)
  have hexp : Complex.exp ((φ' : ℂ) * Complex.I) = Complex.exp ((θ : ℂ) * Complex.I) := by
    have h1 : pcirc r φ' = pcirc r θ := by
      have harg : (φ' : ℂ) * Complex.I =
          (φ : ℂ) * Complex.I + ((-((n₀ : ℝ) * (2 * Real.pi)) : ℝ) : ℂ) * Complex.I := by
        dsimp [φ']; push_cast; ring
      rw [pcirc, harg, Complex.exp_add, hper, mul_one]
      exact hzeq.symm
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') h1
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hk' : (((φ' - θ - (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 0 := by
    push_cast; linear_combination hk
  have him : φ' - θ - (k : ℝ) * (2 * Real.pi) = 0 :=
    Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hk').resolve_right Complex.I_ne_zero)
  have hk_lo : -1 ≤ k := by
    have h1 : -(2 * Real.pi) ≤ (k : ℝ) * (2 * Real.pi) := by linarith [hφ'.1, hθ.2, hn₀_lo]
    have h2 : (-1 : ℝ) * (2 * Real.pi) ≤ (k : ℝ) * (2 * Real.pi) := by linarith
    exact_mod_cast le_of_mul_le_mul_right h2 Real.two_pi_pos
  have hk_hi : k < 2 := by
    have h1 : (k : ℝ) * (2 * Real.pi) < 2 * (2 * Real.pi) := by
      linarith [hφ'.2, hθ.1, hn₀_hi, hh2π]
    exact_mod_cast lt_of_mul_lt_mul_right h1 Real.two_pi_pos.le
  refine ⟨k, ?_, ⟨by linarith [hφ'.1], by linarith [hφ'.2]⟩⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

end Complex
