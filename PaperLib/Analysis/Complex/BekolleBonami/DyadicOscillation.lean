module

public import PaperLib.Analysis.Complex.BekolleBonami.Basic

/-!
# Dyadic Bounded Hyperbolic Oscillation and Almost-Constancy on Top Halves

This module proves the equivalence between dyadic bounded hyperbolic oscillation and
almost-constancy on dyadic $3/4$-top halves on the open unit disc `Metric.ball (0 : ℂ) 1` (both
almost everywhere and pointwise), constructs the counterexample weight
`z ↦ ENNReal.ofReal (Real.exp (dyadicHyperbolicDist α z 0 ^ 2))` showing that $1/2$-top-half
constancy is strictly weaker than bounded hyperbolic oscillation, and shows that restricted
dyadic Békollé–Bonami weights on a union of dyadic top halves recover almost-everywhere dyadic
bounded hyperbolic oscillation from almost-constancy on $3/4$-top halves.

## Main declarations

* `Complex.HasAEDyadicBddHypOscOnWith.isAlmostConstOnTopHalvesWith`,
  `Complex.HasAEDyadicBddHypOscOn.isAlmostConstOnTopHalves`:
  dyadic bounded hyperbolic oscillation implies almost-constancy on $3/4$-top halves on any set.
* `Complex.IsPointwiseAlmostConstOnTopHalvesWith.hasDyadicBddHypOscOnWith`,
  `Complex.IsAlmostConstOnTopHalvesWith.hasAEDyadicBddHypOscOnWith`,
  `Complex.hasDyadicBddHypOscOn_ball_iff_isPointwiseAlmostConstOnTopHalves`,
  `Complex.hasAEDyadicBddHypOscOn_ball_iff_isAlmostConstOnTopHalves`:
  quantitative and qualitative equivalences on `Metric.ball (0 : ℂ) 1`.
* `Complex.dyadicHyperbolicDist_sq_exp_eq_on_dyadicTopHalf`,
  `Complex.not_hasAEDyadicBddHypOscOn_exp_dyadicHyperbolicDist_sq`,
  `Complex.not_hasDyadicBddHypOscOn_exp_dyadicHyperbolicDist_sq`:
  counterexample showing that constancy on $1/2$-top halves does not imply dyadic bounded
  hyperbolic oscillation.
* `Complex.IsDyadicBekolleBonamiB1.hasAEDyadicBddHypOscOn`,
  `Complex.IsDyadicBekolleBonamiBp.hasAEDyadicBddHypOscOn`,
  `Complex.IsDyadicBekolleBonami.hasAEDyadicBddHypOscOn`,
  `Complex.IsDyadicBekolleBonami.hasAEDyadicBddHypOscOn_iff_isAlmostConstOnTopHalves`:
  restricted dyadic Békollé–Bonami weights on a union of dyadic top halves are of dyadic bounded
  hyperbolic oscillation if and only if they are almost constant on $3/4$-top halves.
-/

@[expose] public section

namespace Complex

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

/-! ### Auxiliary area, tree, and essential-oscillation lemmas -/

private lemma diskArea_restrict_ball : diskArea.restrict (ball (0 : ℂ) 1) = diskArea := by
  rw [diskArea_def, Measure.restrict_smul, Measure.restrict_restrict_of_subset Subset.rfl]

private lemma diskArea_dyadicTopHalf_pos (α : ℝ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (n k : ℕ) : 0 < diskArea (dyadicTopHalf α ρ n k) := by
  have hlen0 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
  have hlen1 : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  rw [dyadicTopHalf_def, diskArea_carlesonTopHalf hρ0.le hρ1 hlen0.le hlen1, ENNReal.ofReal_pos]
  set len : ℝ := (2 : ℝ)⁻¹ ^ n
  have hfac : len * ((1 - (1 - ρ) * len) ^ 2 - (1 - len) ^ 2) =
      ρ * len ^ 2 * (2 - (2 - ρ) * len) := by ring
  rw [hfac]
  have hle : (2 - ρ) * len ≤ 2 - ρ := mul_le_of_le_one_right (by linarith) hlen1
  exact mul_pos (mul_pos hρ0 (sq_pos_of_pos hlen0)) (by linarith)

private lemma dyadicSquare_subset_ancestor (α : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    ∀ k : ℕ, dyadicSquare α n k ⊆ dyadicSquare α m (k / 2 ^ (n - m)) := by
  induction n, hmn using Nat.le_induction with
  | base => intro k; simp
  | succ n _ ih =>
    intro k
    have hdiv : k / 2 / 2 ^ (n - m) = k / 2 ^ (n + 1 - m) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ', show n + 1 - m = n - m + 1 by omega]
    exact (dyadicSquare_subset_parent α n k).trans (by simpa [hdiv] using ih (k / 2))

private lemma diskArea_dyadicSquare_ancestor_le (α : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    ∀ k₁ k₂ : ℕ, diskArea (dyadicSquare α m k₁) ≤ 4 ^ (n - m) * diskArea (dyadicSquare α n k₂) := by
  induction n, hmn using Nat.le_induction with
  | base =>
    intro k₁ k₂
    have hlen0 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ m := by positivity
    have hlen1 : (2 : ℝ)⁻¹ ^ m ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    rw [dyadicSquare_def, dyadicSquare_def, diskArea_carlesonSquare hlen0 hlen1,
      diskArea_carlesonSquare hlen0 hlen1, Nat.sub_self, pow_zero, one_mul]
  | succ n _ ih =>
    intro k₁ k₂
    have hstep : diskArea (dyadicSquare α n 0) ≤ 4 * diskArea (dyadicSquare α (n + 1) k₂) := by
      have hlen0 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (n + 1) := by positivity
      have hlen2 : 2 * (2 : ℝ)⁻¹ ^ (n + 1) = (2 : ℝ)⁻¹ ^ n := by rw [pow_succ']; ring
      have hlen2_le : 2 * (2 : ℝ)⁻¹ ^ (n + 1) ≤ 1 := by
        rw [hlen2]; exact pow_le_one₀ (by positivity) (by norm_num)
      rw [dyadicSquare_def, dyadicSquare_def, ← hlen2]
      exact diskArea_carlesonSquare_two_mul_le _ _ hlen0 hlen2_le
    calc diskArea (dyadicSquare α m k₁)
        ≤ 4 ^ (n - m) * diskArea (dyadicSquare α n 0) := ih k₁ 0
      _ ≤ 4 ^ (n - m) * (4 * diskArea (dyadicSquare α (n + 1) k₂)) :=
          mul_le_mul' le_rfl hstep
      _ = 4 ^ (n + 1 - m) * diskArea (dyadicSquare α (n + 1) k₂) := by
          rw [show n + 1 - m = n - m + 1 by omega, pow_succ]; ring

private lemma diskArea_dyadicSquare_le_four_mul_topHalf (α : ℝ) {n₀ n_i k₀ k_i : ℕ}
    (hni : n₀ ≤ n_i) :
    diskArea (dyadicSquare α n₀ k₀) ≤
      4 * 4 ^ (n_i - n₀) * diskArea (dyadicTopHalf α (1 / 2) n_i k_i) := by
  have h1 : diskArea (dyadicSquare α n₀ k₀) ≤
      4 ^ (n_i - n₀) * diskArea (dyadicSquare α n_i k_i) :=
    diskArea_dyadicSquare_ancestor_le α hni k₀ k_i
  have h2 : diskArea (dyadicSquare α n_i k_i) ≤ 4 * diskArea (dyadicTopHalf α (1 / 2) n_i k_i) := by
    have hlen0 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n_i := by positivity
    have hlen1 : (2 : ℝ)⁻¹ ^ n_i ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    exact diskArea_carlesonSquare_le_four_mul_topHalf hlen0 hlen1
  calc diskArea (dyadicSquare α n₀ k₀)
      ≤ 4 ^ (n_i - n₀) * diskArea (dyadicSquare α n_i k_i) := h1
    _ ≤ 4 ^ (n_i - n₀) * (4 * diskArea (dyadicTopHalf α (1 / 2) n_i k_i)) :=
        mul_le_mul' le_rfl h2
    _ = 4 * 4 ^ (n_i - n₀) * diskArea (dyadicTopHalf α (1 / 2) n_i k_i) := by ring

private lemma dyadicTopHalf_half_subset_three_quarters_parent (α : ℝ) (n k : ℕ) :
    dyadicTopHalf α (1 / 2) (n + 1) k ⊆ dyadicTopHalf α (3 / 4) n (k / 2) := by
  rw [dyadicTopHalf_three_quarters_eq_union]
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · nth_rw 1 [show k = 2 * (k / 2) by omega]
    exact Set.subset_union_right.trans Set.subset_union_left
  · nth_rw 1 [show k = 2 * (k / 2) + 1 by omega]
    exact Set.subset_union_right

private lemma dyadicTopHalf_half_subset_three_quarters_self (α : ℝ) (n k : ℕ) :
    dyadicTopHalf α (1 / 2) n k ⊆ dyadicTopHalf α (3 / 4) n k := by
  rw [dyadicTopHalf_three_quarters_eq_union]
  exact Set.subset_union_left.trans Set.subset_union_left

private lemma exists_essential_bounds_of_ae_ratio {ν : Measure ℂ} {C : ℝ≥0} (hC : 1 ≤ C)
    {w : ℂ → ℝ≥0∞} (hw : ∀ᵐ z ∂ν, ∀ᵐ ζ ∂ν, w z ≤ (C : ℝ≥0∞) * w ζ) :
    ∃ m M : ℝ≥0∞, M ≤ (C : ℝ≥0∞) * m ∧ ∀ᵐ z ∂ν, m ≤ w z ∧ w z ≤ M := by
  let m : ℝ≥0∞ := sSup {b : ℝ≥0∞ | ∀ᵐ z ∂ν, b ≤ w z}
  let M : ℝ≥0∞ := sInf {a : ℝ≥0∞ | ∀ᵐ z ∂ν, w z ≤ a}
  have hm_ae : ∀ᵐ z ∂ν, m ≤ w z := by
    by_cases hm0 : m = 0
    · exact Filter.Eventually.of_forall fun _ ↦ hm0 ▸ bot_le
    · by_cases hmtop : m = ⊤
      · have hall : ∀ n : ℕ, ∀ᵐ z ∂ν, (n : ℝ≥0∞) ≤ w z := fun n ↦ by
          obtain ⟨b, hb, hlt⟩ := lt_sSup_iff.mp (hmtop ▸ ENNReal.natCast_lt_top n)
          filter_upwards [hb] with z hz using hlt.le.trans hz
        filter_upwards [ae_all_iff.mpr hall] with z hz
        rw [hmtop, top_le_iff]
        by_contra hne
        obtain ⟨n, hn⟩ := exists_nat_gt (w z).toReal
        have h3 : (n : ℝ) ≤ (w z).toReal := by
          simpa using ENNReal.toReal_mono hne (hz n)
        linarith
      · have hm_pos : 0 < m.toReal := ENNReal.toReal_pos hm0 hmtop
        have hall : ∀ n : ℕ, ∀ᵐ z ∂ν, ENNReal.ofReal (m.toReal - 1 / ((n : ℝ) + 1)) ≤ w z :=
          fun n ↦ by
            have hlt : ENNReal.ofReal (m.toReal - 1 / ((n : ℝ) + 1)) < m := by
              nth_rw 2 [← ENNReal.ofReal_toReal hmtop]
              exact (ENNReal.ofReal_lt_ofReal_iff hm_pos).mpr
                (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
            obtain ⟨b, hb, hblt⟩ := lt_sSup_iff.mp hlt
            filter_upwards [hb] with z hz using hblt.le.trans hz
        filter_upwards [ae_all_iff.mpr hall] with z hz
        by_contra hlt
        push Not at hlt
        have hztop : w z ≠ ⊤ := (hlt.trans_le le_top).ne
        have hreal : (w z).toReal < m.toReal := (ENNReal.toReal_lt_toReal hztop hmtop).mpr hlt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hreal)
        have hreal_le := ENNReal.toReal_mono hztop (hz n)
        rw [ENNReal.toReal_ofReal'] at hreal_le
        linarith [le_max_left (m.toReal - 1 / ((n : ℝ) + 1)) 0]
  have hM_ae : ∀ᵐ z ∂ν, w z ≤ M := by
    by_cases hMtop : M = ⊤
    · exact Filter.Eventually.of_forall fun _ ↦ hMtop ▸ le_top
    · have hall : ∀ n : ℕ, ∀ᵐ z ∂ν, w z ≤ M + ((n : ℝ≥0∞) + 1)⁻¹ := fun n ↦ by
        have hlt : M < M + ((n : ℝ≥0∞) + 1)⁻¹ :=
          ENNReal.lt_add_right hMtop (ENNReal.inv_ne_zero.mpr (by simp))
        obtain ⟨a, ha, halt⟩ := sInf_lt_iff.mp hlt
        filter_upwards [ha] with z hz using hz.trans halt.le
      filter_upwards [ae_all_iff.mpr hall] with z hz
      exact ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ by
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr hε)
        have hle : ((n : ℝ≥0∞) + 1)⁻¹ ≤ (ε : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_coe_nnreal,
            show ((n : ℝ≥0∞) + 1)⁻¹ = ENNReal.ofReal (1 / ((n : ℝ) + 1)) by
              rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]; simp [ENNReal.ofReal_add]]
          exact ENNReal.ofReal_le_ofReal hn.le
        exact (hz n).trans (add_le_add le_rfl hle)
  have hMCm : M ≤ (C : ℝ≥0∞) * m := by
    by_contra hgt
    push Not at hgt
    have hC0 : (C : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (zero_lt_one.trans_le hC).ne'
    have hCtop : (C : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
    have hm_lt : m < M / (C : ℝ≥0∞) :=
      (ENNReal.lt_div_iff_mul_lt (Or.inl hC0) (Or.inl hCtop)).mpr ((mul_comm (C : ℝ≥0∞) m) ▸ hgt)
    obtain ⟨b, hmb, hbM⟩ := exists_between hm_lt
    have hCb_lt : (C : ℝ≥0∞) * b < M :=
      (mul_comm (C : ℝ≥0∞) b) ▸ (ENNReal.lt_div_iff_mul_lt (Or.inl hC0) (Or.inl hCtop)).mp hbM
    have hnot_b : ¬ ∀ᵐ z ∂ν, b ≤ w z := fun h ↦ hmb.not_ge (le_sSup h)
    have hnot_Cb : ¬ ∀ᵐ z ∂ν, w z ≤ (C : ℝ≥0∞) * b := fun h ↦ hCb_lt.not_ge (sInf_le h)
    have hex : ∃ z, (∀ᵐ ζ ∂ν, w z ≤ (C : ℝ≥0∞) * w ζ) ∧ ¬ w z ≤ (C : ℝ≥0∞) * b := by
      by_contra hno; push Not at hno
      exact hnot_Cb (by filter_upwards [hw] with z hz using hno z hz)
    obtain ⟨z₀, hz₀_ae, hz₀_gt⟩ := hex
    have hCb_lt_z₀ : (C : ℝ≥0∞) * b < w z₀ := lt_of_not_ge hz₀_gt
    exact hnot_b (by
      filter_upwards [hz₀_ae] with ζ hζ
      exact le_of_not_ge fun hle ↦ (hCb_lt_z₀.trans_le hζ).not_ge (mul_le_mul' le_rfl hle))
  exact ⟨m, M, hMCm, hm_ae.and hM_ae⟩

private lemma ratio_le_of_almostConst_ancestor {α : ℝ} {C : ℝ≥0} {w : ℂ → ℝ≥0∞}
    {S : Set ℂ} (hS_ne : ∀ n k, k < 2 ^ n → (S ∩ dyadicTopHalf α (1 / 2) n k).Nonempty)
    (hS_const : ∀ n k, k < 2 ^ n →
      ∀ x ∈ S ∩ dyadicTopHalf α (3 / 4) n k, ∀ y ∈ S ∩ dyadicTopHalf α (3 / 4) n k,
        w x ≤ C * w y)
    (m : ℕ) :
    ∀ d k : ℕ, k < 2 ^ (m + d) →
      ∀ x ∈ S ∩ dyadicTopHalf α (1 / 2) (m + d) k,
      ∀ y ∈ S ∩ dyadicTopHalf α (1 / 2) m (k / 2 ^ d),
        w x ≤ (C : ℝ≥0∞) ^ max 1 d * w y ∧ w y ≤ (C : ℝ≥0∞) ^ max 1 d * w x := by
  intro d
  induction d with
  | zero =>
    intro k hk x hx y hy
    simp only [Nat.add_zero, pow_zero, Nat.div_one] at hx hy ⊢
    rw [show max 1 0 = 1 by decide, pow_one]
    exact ⟨hS_const m k hk x ⟨hx.1, dyadicTopHalf_half_subset_three_quarters_self α m k hx.2⟩
        y ⟨hy.1, dyadicTopHalf_half_subset_three_quarters_self α m k hy.2⟩,
      hS_const m k hk y ⟨hy.1, dyadicTopHalf_half_subset_three_quarters_self α m k hy.2⟩
        x ⟨hx.1, dyadicTopHalf_half_subset_three_quarters_self α m k hx.2⟩⟩
  | succ d ih =>
    intro k hk x hx y hy
    have hk_par : k / 2 < 2 ^ (m + d) := by rw [← add_assoc, pow_succ] at hk; omega
    have hdiv_eq : k / 2 / 2 ^ d = k / 2 ^ (d + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    by_cases hd0 : d = 0
    · subst hd0; simp only [Nat.add_zero] at hk_par hx hy ⊢
      rw [show max 1 (0 + 1) = 1 by decide, pow_one]
      have hx34 : x ∈ S ∩ dyadicTopHalf α (3 / 4) m (k / 2) :=
        ⟨hx.1, dyadicTopHalf_half_subset_three_quarters_parent α m k hx.2⟩
      have hy34 : y ∈ S ∩ dyadicTopHalf α (3 / 4) m (k / 2) :=
        ⟨hy.1, dyadicTopHalf_half_subset_three_quarters_self α m (k / 2) hy.2⟩
      exact ⟨hS_const m (k / 2) hk_par x hx34 y hy34,
        hS_const m (k / 2) hk_par y hy34 x hx34⟩
    · obtain ⟨p, hp⟩ := hS_ne (m + d) (k / 2) hk_par
      have hy' : y ∈ S ∩ dyadicTopHalf α (1 / 2) m (k / 2 / 2 ^ d) := by rwa [hdiv_eq]
      obtain ⟨hpy, hyp⟩ := ih (k / 2) hk_par p hp y hy'
      have hx34 : x ∈ S ∩ dyadicTopHalf α (3 / 4) (m + d) (k / 2) :=
        ⟨hx.1, dyadicTopHalf_half_subset_three_quarters_parent α (m + d) k hx.2⟩
      have hp34 : p ∈ S ∩ dyadicTopHalf α (3 / 4) (m + d) (k / 2) :=
        ⟨hp.1, dyadicTopHalf_half_subset_three_quarters_self α (m + d) (k / 2) hp.2⟩
      have hmax : 1 + max 1 d = max 1 (d + 1) := by omega
      constructor
      · calc w x ≤ (C : ℝ≥0∞) * w p := hS_const (m + d) (k / 2) hk_par x hx34 p hp34
          _ ≤ (C : ℝ≥0∞) * ((C : ℝ≥0∞) ^ max 1 d * w y) := mul_le_mul' le_rfl hpy
          _ = (C : ℝ≥0∞) ^ max 1 (d + 1) * w y := by rw [← hmax, pow_add, pow_one, mul_assoc]
      · calc w y ≤ (C : ℝ≥0∞) ^ max 1 d * w p := hyp
          _ ≤ (C : ℝ≥0∞) ^ max 1 d * ((C : ℝ≥0∞) * w x) :=
              mul_le_mul' le_rfl (hS_const (m + d) (k / 2) hk_par p hp34 x hx34)
          _ = (C : ℝ≥0∞) ^ max 1 (d + 1) * w x := by
              rw [← hmax, add_comm, pow_add, pow_one, mul_assoc]

private lemma abs_log_sub_log_le_of_mul_pow_le {w : ℂ → ℝ≥0∞} {z ζ : ℂ}
    (hz0 : 0 < w z) (hztop : w z < ∞) (hζ0 : 0 < w ζ) (hζtop : w ζ < ∞)
    {M : ℝ} (hM1 : 1 ≤ M) {E : ℝ}
    (h1 : w z ≤ ENNReal.ofReal M * ENNReal.ofReal (Real.exp E) * w ζ)
    (h2 : w ζ ≤ ENNReal.ofReal M * ENNReal.ofReal (Real.exp E) * w z) :
    |Real.log (w z).toReal - Real.log (w ζ).toReal| ≤ Real.log M + E := by
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  have htoReal : ∀ {u v : ℂ}, 0 < w u → w u < ∞ → 0 < w v → w v < ∞ →
      w u ≤ ENNReal.ofReal M * ENNReal.ofReal (Real.exp E) * w v →
      Real.log (w u).toReal - Real.log (w v).toReal ≤ Real.log M + E := by
    intro u v hu0 hutop hv0 hvtop huv
    have hu_pos : 0 < (w u).toReal := ENNReal.toReal_pos hu0.ne' hutop.ne
    have hv_pos : 0 < (w v).toReal := ENNReal.toReal_pos hv0.ne' hvtop.ne
    have hprod_ne : ENNReal.ofReal M * ENNReal.ofReal (Real.exp E) * w v ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        hvtop.ne
    have hreal : (w u).toReal ≤ M * Real.exp E * (w v).toReal := by
      have h := ENNReal.toReal_mono hprod_ne huv
      rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM0.le,
        ENNReal.toReal_ofReal (Real.exp_pos E).le] at h
    have hlog := Real.log_le_log hu_pos hreal
    rw [Real.log_mul (mul_pos hM0 (Real.exp_pos E)).ne' hv_pos.ne',
      Real.log_mul hM0.ne' (Real.exp_pos E).ne', Real.log_exp] at hlog
    linarith
  exact abs_le.mpr ⟨by linarith [htoReal hζ0 hζtop hz0 hztop h2],
    htoReal hz0 hztop hζ0 hζtop h1⟩

private lemma abs_log_sub_log_le_of_almostConstOn_subset {α : ℝ} {C : ℝ≥0} (hC : 1 ≤ C)
    {w : ℂ → ℝ≥0∞} {S : Set ℂ} (hS_ball : S ⊆ ball (0 : ℂ) 1)
    (hS_fin : ∀ z ∈ S, 0 < w z ∧ w z < ∞)
    (hS_ne : ∀ n k, k < 2 ^ n → (S ∩ dyadicTopHalf α (1 / 2) n k).Nonempty)
    (hS_const : ∀ n k, k < 2 ^ n →
      ∀ x ∈ S ∩ dyadicTopHalf α (3 / 4) n k, ∀ y ∈ S ∩ dyadicTopHalf α (3 / 4) n k,
        w x ≤ C * w y)
    {z ζ : ℂ} (hz : z ∈ S) (hζ : ζ ∈ S) :
    |Real.log (w z).toReal - Real.log (w ζ).toReal| ≤
      (2 * Real.log (C : ℝ)) * (1 + dyadicHyperbolicDist α z ζ) := by
  let n₁ := dyadicGen z
  let k₁ := dyadicIdx α z
  let n₂ := dyadicGen ζ
  let k₂ := dyadicIdx α ζ
  let m := dyadicLCAGen α z ζ
  have hm1 : m ≤ n₁ := (dyadicLCAGen_le_min α z ζ).trans (min_le_left _ _)
  have hm2 : m ≤ n₂ := (dyadicLCAGen_le_min α z ζ).trans (min_le_right _ _)
  have hk₁ : k₁ < 2 ^ n₁ := dyadicIdx_lt_two_pow α z
  have hk₂ : k₂ < 2 ^ n₂ := dyadicIdx_lt_two_pow α ζ
  have hk0_eq : k₁ / 2 ^ (n₁ - m) = k₂ / 2 ^ (n₂ - m) := dyadicLCAGen_spec α z ζ
  have hk0_lt : k₁ / 2 ^ (n₁ - m) < 2 ^ m := by
    have hpow : 2 ^ n₁ = 2 ^ (n₁ - m) * 2 ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hm1]
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    linarith [show 2 ^ m * 2 ^ (n₁ - m) = 2 ^ n₁ by rw [mul_comm, hpow]]
  obtain ⟨p, hp⟩ := hS_ne m (k₁ / 2 ^ (n₁ - m)) hk0_lt
  have hz_tile : z ∈ S ∩ dyadicTopHalf α (1 / 2) (m + (n₁ - m)) k₁ := by
    rw [Nat.add_sub_cancel' hm1]
    exact ⟨hz, mem_dyadicTopHalf_dyadicGen_dyadicIdx α (hS_ball hz)⟩
  have hζ_tile : ζ ∈ S ∩ dyadicTopHalf α (1 / 2) (m + (n₂ - m)) k₂ := by
    rw [Nat.add_sub_cancel' hm2]
    exact ⟨hζ, mem_dyadicTopHalf_dyadicGen_dyadicIdx α (hS_ball hζ)⟩
  have hp₁ : p ∈ S ∩ dyadicTopHalf α (1 / 2) m (k₁ / 2 ^ (n₁ - m)) := hp
  have hp₂ : p ∈ S ∩ dyadicTopHalf α (1 / 2) m (k₂ / 2 ^ (n₂ - m)) := by rwa [← hk0_eq]
  obtain ⟨hzp, hpz⟩ := ratio_le_of_almostConst_ancestor hS_ne hS_const m (n₁ - m) k₁
    (by rw [Nat.add_sub_cancel' hm1]; exact hk₁) z hz_tile p hp₁
  obtain ⟨hζp, hpζ⟩ := ratio_le_of_almostConst_ancestor hS_ne hS_const m (n₂ - m) k₂
    (by rw [Nat.add_sub_cancel' hm2]; exact hk₂) ζ hζ_tile p hp₂
  let expBound : ℕ := max 1 (n₁ - m) + max 1 (n₂ - m)
  have hC1 : (1 : ℝ≥0∞) ≤ (C : ℝ≥0∞) := by exact_mod_cast hC
  have hpow_le : (C : ℝ≥0∞) ^ expBound ≤ (C : ℝ≥0∞) ^ (2 * (1 + (max n₁ n₂ - m))) := by
    refine pow_le_pow_right₀ hC1 ?_; dsimp [expBound]; omega
  have hbridge : ∀ {a b : ℕ} {u v : ℂ}, a + b = expBound →
      w u ≤ (C : ℝ≥0∞) ^ a * w p → w p ≤ (C : ℝ≥0∞) ^ b * w v →
      w u ≤ (C : ℝ≥0∞) ^ (2 * (1 + (max n₁ n₂ - m))) * w v := by
    intro a b u v hab hu hv
    calc w u ≤ (C : ℝ≥0∞) ^ a * w p := hu
      _ ≤ (C : ℝ≥0∞) ^ a * ((C : ℝ≥0∞) ^ b * w v) := mul_le_mul' le_rfl hv
      _ = (C : ℝ≥0∞) ^ expBound * w v := by rw [← mul_assoc, ← pow_add, hab]
      _ ≤ (C : ℝ≥0∞) ^ (2 * (1 + (max n₁ n₂ - m))) * w v := mul_le_mul' hpow_le le_rfl
  have hwzζ : w z ≤ (C : ℝ≥0∞) ^ (2 * (1 + (max n₁ n₂ - m))) * w ζ := hbridge rfl hzp hpζ
  have hwζz : w ζ ≤ (C : ℝ≥0∞) ^ (2 * (1 + (max n₁ n₂ - m))) * w z :=
    hbridge (add_comm _ _) hζp hpz
  have hCpos : 0 < (C : ℝ) := zero_lt_one.trans_le hC
  have hpow_exp : (C : ℝ≥0∞) ^ (2 * (1 + (max n₁ n₂ - m))) =
      ENNReal.ofReal 1 * ENNReal.ofReal (Real.exp ((2 * Real.log (C : ℝ)) *
        (1 + dyadicHyperbolicDist α z ζ))) := by
    rw [ENNReal.ofReal_one, one_mul, dyadicHyperbolicDist_def]
    have hexp : Real.exp ((2 * Real.log (C : ℝ)) * (1 + ((max n₁ n₂ - m : ℕ) : ℝ))) =
        (C : ℝ) ^ (2 * (1 + (max n₁ n₂ - m))) := by
      rw [show (2 * Real.log (C : ℝ)) * (1 + ((max n₁ n₂ - m : ℕ) : ℝ)) =
          ((2 * (1 + (max n₁ n₂ - m)) : ℕ) : ℝ) * Real.log (C : ℝ) by push_cast; ring,
        Real.exp_nat_mul, Real.exp_log hCpos]
    rw [hexp, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_pow (NNReal.coe_nonneg C)]
  rw [hpow_exp] at hwzζ hwζz
  obtain ⟨hz0, hztop⟩ := hS_fin z hz
  obtain ⟨hζ0, hζtop⟩ := hS_fin ζ hζ
  have hbd := abs_log_sub_log_le_of_mul_pow_le hz0 hztop hζ0 hζtop le_rfl hwzζ hwζz
  rwa [Real.log_one, zero_add] at hbd

/-! ### Top-half almost-constancy equivalence on `ball 0 1` -/

/-- Almost-everywhere dyadic bounded hyperbolic oscillation with constant `L` on `Ω` implies
almost-constancy on dyadic `3 / 4`-top halves intersected with `Ω` with constant
`Real.exp (3 * L)`. -/
theorem HasAEDyadicBddHypOscOnWith.isAlmostConstOnTopHalvesWith {α : ℝ} {Ω : Set ℂ} {L : ℝ}
    {w : ℂ → ℝ≥0∞} (hw : HasAEDyadicBddHypOscOnWith α Ω L w) :
    IsAlmostConstOnTopHalvesWith α Ω (Real.exp (3 * L)).toNNReal w := by
  rw [hasAEDyadicBddHypOscOnWith_iff] at hw
  rcases hw with ⟨hL0, hfin, hosc⟩
  rw [isAlmostConstOnTopHalvesWith_iff]
  refine ⟨Real.one_le_toNNReal.mpr (Real.one_le_exp (by positivity)), hfin, fun n k hk ↦ ?_⟩
  have hsub_Ω : diskArea.restrict (dyadicTopHalf α (3 / 4) n k ∩ Ω) ≤ diskArea.restrict Ω :=
    Measure.restrict_mono Set.inter_subset_right le_rfl
  have hsub_T : diskArea.restrict (dyadicTopHalf α (3 / 4) n k ∩ Ω) ≤
      diskArea.restrict (dyadicTopHalf α (3 / 4) n k) :=
    Measure.restrict_mono Set.inter_subset_left le_rfl
  have hmem_T : ∀ᵐ z ∂diskArea.restrict (dyadicTopHalf α (3 / 4) n k ∩ Ω),
      z ∈ dyadicTopHalf α (3 / 4) n k :=
    ae_mono hsub_T (ae_restrict_mem measurableSet_carlesonTopHalf)
  have hfin_T : ∀ᵐ z ∂diskArea.restrict (dyadicTopHalf α (3 / 4) n k ∩ Ω), 0 < w z ∧ w z < ∞ :=
    ae_mono hsub_Ω hfin
  have hosc_T : ∀ᵐ z ∂diskArea.restrict (dyadicTopHalf α (3 / 4) n k ∩ Ω),
      ∀ᵐ ζ ∂diskArea.restrict (dyadicTopHalf α (3 / 4) n k ∩ Ω),
        |Real.log (w z).toReal - Real.log (w ζ).toReal| ≤ L * (1 + dyadicHyperbolicDist α z ζ) :=
    ae_mono hsub_Ω (by
      filter_upwards [hosc] with z hz
      exact ae_mono hsub_Ω hz)
  filter_upwards [hmem_T, hfin_T, hosc_T] with z hzT ⟨hz0, hztop⟩ hz_osc
  filter_upwards [hmem_T, hfin_T, hz_osc] with ζ hζT ⟨hζ0, hζtop⟩ hbd
  have hd : dyadicHyperbolicDist α z ζ ≤ 2 :=
    dyadicHyperbolicDist_le_two_of_mem_dyadicTopHalf_three_quarters hk hzT hζT
  have hlog : Real.log (w z).toReal - Real.log (w ζ).toReal ≤ 3 * L :=
    (le_abs_self _).trans <| hbd.trans (by nlinarith)
  have hexp_le : (w z).toReal ≤ Real.exp (3 * L) * (w ζ).toReal := by
    rw [← Real.exp_log (ENNReal.toReal_pos hz0.ne' hztop.ne),
      ← Real.exp_log (ENNReal.toReal_pos hζ0.ne' hζtop.ne), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [← ENNReal.ofReal_toReal hztop.ne, ← ENNReal.ofReal_toReal hζtop.ne,
    show (↑(Real.exp (3 * L)).toNNReal : ℝ≥0∞) = ENNReal.ofReal (Real.exp (3 * L)) from rfl,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal hexp_le

/-- Almost-everywhere dyadic bounded hyperbolic oscillation on `Ω` implies almost-constancy on
dyadic `3 / 4`-top halves on `Ω`. -/
theorem HasAEDyadicBddHypOscOn.isAlmostConstOnTopHalves {α : ℝ} {Ω : Set ℂ} {w : ℂ → ℝ≥0∞}
    (hw : HasAEDyadicBddHypOscOn α Ω w) : IsAlmostConstOnTopHalves α Ω w := by
  rw [hasAEDyadicBddHypOscOn_iff] at hw
  obtain ⟨L, hL⟩ := hw
  exact ⟨_, hL.isAlmostConstOnTopHalvesWith⟩

/-- Pointwise almost-constancy on dyadic `3 / 4`-top halves on `ball 0 1` with constant `C`
implies pointwise dyadic bounded hyperbolic oscillation on `ball 0 1` with constant
`2 * Real.log C`. -/
theorem IsPointwiseAlmostConstOnTopHalvesWith.hasDyadicBddHypOscOnWith {α : ℝ} {C : ℝ≥0}
    {w : ℂ → ℝ≥0∞} (hw : IsPointwiseAlmostConstOnTopHalvesWith α (ball (0 : ℂ) 1) C w) :
    HasDyadicBddHypOscOnWith α (ball (0 : ℂ) 1) (2 * Real.log (C : ℝ)) w := by
  rw [isPointwiseAlmostConstOnTopHalvesWith_iff] at hw
  rcases hw with ⟨hC, hfin, halm⟩
  rw [hasDyadicBddHypOscOnWith_iff]
  refine ⟨mul_nonneg (by norm_num) (Real.log_nonneg hC), hfin, fun z hz ζ hζ ↦ ?_⟩
  refine abs_log_sub_log_le_of_almostConstOn_subset (S := ball (0 : ℂ) 1) hC Subset.rfl
    (fun u hu ↦ hfin u ⟨hu, hu⟩)
    (fun n k _ ↦ ?_)
    (fun n k hk x hx y hy ↦ halm n k hk x ⟨hx.2, hx.1⟩ y ⟨hy.2, hy.1⟩)
    hz.1 hζ.1
  have hpos : 0 < diskArea (dyadicTopHalf α (1 / 2) n k) :=
    diskArea_dyadicTopHalf_pos α (by norm_num) (by norm_num) n k
  have hne : (dyadicTopHalf α (1 / 2) n k).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, measure_empty] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨p, hp⟩ := hne
  exact ⟨p, hp.1, hp⟩

private lemma exists_mem_dyadicTopHalf_of_ae {α : ℝ} {n k : ℕ} {P : ℂ → Prop}
    (hP : ∀ᵐ z ∂diskArea, P z) :
    ∃ z ∈ dyadicTopHalf α (1 / 2) n k, P z := by
  have hT_pos : 0 < diskArea (dyadicTopHalf α (1 / 2) n k) :=
    diskArea_dyadicTopHalf_pos α (by norm_num) (by norm_num) n k
  by_contra hno
  have h0 : ∀ᵐ z ∂diskArea.restrict (dyadicTopHalf α (1 / 2) n k), False := by
    filter_upwards [ae_restrict_mem measurableSet_carlesonTopHalf,
      ae_mono Measure.restrict_le_self hP] with z hzT hzP
    exact hno ⟨z, hzT, hzP⟩
  rw [ae_iff] at h0
  simp only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] at h0
  exact hT_pos.ne' h0

/-- Almost-everywhere almost-constancy on dyadic `3 / 4`-top halves on `ball 0 1` with constant `C`
implies almost-everywhere dyadic bounded hyperbolic oscillation on `ball 0 1` with constant
`2 * Real.log C`. -/
theorem IsAlmostConstOnTopHalvesWith.hasAEDyadicBddHypOscOnWith {α : ℝ} {C : ℝ≥0}
    {w : ℂ → ℝ≥0∞} (hw : IsAlmostConstOnTopHalvesWith α (ball (0 : ℂ) 1) C w) :
    HasAEDyadicBddHypOscOnWith α (ball (0 : ℂ) 1) (2 * Real.log (C : ℝ)) w := by
  rw [isAlmostConstOnTopHalvesWith_iff] at hw
  rcases hw with ⟨hC, hfin, halm⟩
  rw [diskArea_restrict_ball] at hfin
  have hbounds : ∀ p : ℕ × ℕ, p.2 < 2 ^ p.1 →
      ∃ m M : ℝ≥0∞, M ≤ (C : ℝ≥0∞) * m ∧
        ∀ᵐ z ∂diskArea, z ∈ dyadicTopHalf α (3 / 4) p.1 p.2 → m ≤ w z ∧ w z ≤ M := by
    intro ⟨n, k⟩ hk
    have hsub : dyadicTopHalf α (3 / 4) n k ∩ ball (0 : ℂ) 1 = dyadicTopHalf α (3 / 4) n k :=
      Set.inter_eq_left.mpr (carlesonTopHalf_subset_carlesonSquare.trans carlesonSquare_subset_ball)
    have hrat := halm n k hk
    rw [hsub] at hrat
    obtain ⟨m, M, hMCm, hae⟩ := exists_essential_bounds_of_ae_ratio hC hrat
    exact ⟨m, M, hMCm, (ae_restrict_iff' measurableSet_carlesonTopHalf).mp hae⟩
  choose m M hMCm hmM_ae using hbounds
  have hball_ae : ∀ᵐ z ∂diskArea, z ∈ ball (0 : ℂ) 1 :=
    diskArea_restrict_ball ▸ ae_restrict_mem isOpen_ball.measurableSet
  let S : Set ℂ := {z | z ∈ ball (0 : ℂ) 1 ∧ (0 < w z ∧ w z < ∞) ∧
    ∀ (n k : ℕ) (hk : k < 2 ^ n), z ∈ dyadicTopHalf α (3 / 4) n k →
      m (n, k) hk ≤ w z ∧ w z ≤ M (n, k) hk}
  have hS_ae : ∀ᵐ z ∂diskArea, z ∈ S := by
    have hae_pairs : ∀ᵐ z ∂diskArea, ∀ p : ℕ × ℕ, ∀ (hp : p.2 < 2 ^ p.1),
        z ∈ dyadicTopHalf α (3 / 4) p.1 p.2 → m p hp ≤ w z ∧ w z ≤ M p hp := by
      rw [ae_all_iff]
      intro p
      by_cases hp : p.2 < 2 ^ p.1
      · filter_upwards [hmM_ae p hp] with z hz _ hzT
        exact hz hzT
      · exact Filter.Eventually.of_forall fun _ hp' ↦ (hp hp').elim
    filter_upwards [hball_ae, hfin, hae_pairs] with z hzb hzw hzp
    exact ⟨hzb, hzw, fun n k hk hzT ↦ hzp (n, k) hk hzT⟩
  have hS_ne : ∀ n k, k < 2 ^ n → (S ∩ dyadicTopHalf α (1 / 2) n k).Nonempty := fun n k _ ↦ by
    obtain ⟨z, hzT, hzS⟩ := exists_mem_dyadicTopHalf_of_ae (α := α) (n := n) (k := k) hS_ae
    exact ⟨z, hzS, hzT⟩
  have hS_const : ∀ n k, k < 2 ^ n →
      ∀ x ∈ S ∩ dyadicTopHalf α (3 / 4) n k, ∀ y ∈ S ∩ dyadicTopHalf α (3 / 4) n k,
        w x ≤ C * w y := fun n k hk x hx y hy ↦ by
    have hx_bd := hx.1.2.2 n k hk hx.2
    have hy_bd := hy.1.2.2 n k hk hy.2
    exact hx_bd.2.trans ((hMCm (n, k) hk).trans (mul_le_mul' le_rfl hy_bd.1))
  rw [hasAEDyadicBddHypOscOnWith_iff, diskArea_restrict_ball]
  refine ⟨mul_nonneg (by norm_num) (Real.log_nonneg hC), hfin, ?_⟩
  filter_upwards [hS_ae] with z hz
  filter_upwards [hS_ae] with ζ hζ
  exact abs_log_sub_log_le_of_almostConstOn_subset (S := S) hC
    (fun _ hu ↦ hu.1) (fun _ hu ↦ hu.2.1) hS_ne hS_const hz hζ

/-- Pointwise dyadic bounded hyperbolic oscillation on `ball 0 1` is equivalent to pointwise
almost-constancy on dyadic `3 / 4`-top halves (`\label{prop:dyadic-bho-equivalence}`(ii),
`\label{EquivalenceBoundedHybolicOscillation}`). -/
theorem hasDyadicBddHypOscOn_ball_iff_isPointwiseAlmostConstOnTopHalves (α : ℝ)
    (w : ℂ → ℝ≥0∞) :
    HasDyadicBddHypOscOn α (ball (0 : ℂ) 1) w ↔
      ∃ C : ℝ≥0, IsPointwiseAlmostConstOnTopHalvesWith α (ball (0 : ℂ) 1) C w := by
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨_, hL.isPointwiseAlmostConstOnTopHalvesWith⟩
  · rintro ⟨C, hC⟩
    exact ⟨_, hC.hasDyadicBddHypOscOnWith⟩

/-- Almost-everywhere dyadic bounded hyperbolic oscillation on `ball 0 1` is equivalent to
almost-constancy on dyadic `3 / 4`-top halves (`\label{prop:dyadic-bho-equivalence}`(ii),
`\label{EquivalenceBoundedHybolicOscillation}`). -/
theorem hasAEDyadicBddHypOscOn_ball_iff_isAlmostConstOnTopHalves (α : ℝ) (w : ℂ → ℝ≥0∞) :
    HasAEDyadicBddHypOscOn α (ball (0 : ℂ) 1) w ↔
      IsAlmostConstOnTopHalves α (ball (0 : ℂ) 1) w := by
  constructor
  · exact HasAEDyadicBddHypOscOn.isAlmostConstOnTopHalves
  · rintro ⟨C, hC⟩
    exact ⟨_, hC.hasAEDyadicBddHypOscOnWith⟩

/-! ### Counterexample: constancy on `1 / 2`-top halves does not imply bounded oscillation -/

/-- The weight `z ↦ ENNReal.ofReal (Real.exp (dyadicHyperbolicDist α z 0 ^ 2))` is constant on
every standard dyadic `1 / 2`-top half `dyadicTopHalf α (1 / 2) n k` (`k < 2 ^ n`), taking the
constant value `ENNReal.ofReal (Real.exp (n ^ 2))` (`\label{prop:dyadic-bho-equivalence}`(iii)). -/
theorem dyadicHyperbolicDist_sq_exp_eq_on_dyadicTopHalf (α : ℝ) {n k : ℕ} (hk : k < 2 ^ n)
    {z : ℂ} (hz : z ∈ dyadicTopHalf α (1 / 2) n k) :
    ENNReal.ofReal (Real.exp (dyadicHyperbolicDist α z 0 ^ 2)) =
      ENNReal.ofReal (Real.exp ((n : ℝ) ^ 2)) := by
  obtain ⟨hn, _⟩ := eq_dyadicGen_and_dyadicIdx_of_mem_dyadicTopHalf hk hz
  rw [dyadicHyperbolicDist_zero_right, ← hn]

/-- The weight `z ↦ ENNReal.ofReal (Real.exp (dyadicHyperbolicDist α z 0 ^ 2))` fails
almost-everywhere dyadic bounded hyperbolic oscillation on `ball 0 1`
(`\label{prop:dyadic-bho-equivalence}`(iii)). -/
theorem not_hasAEDyadicBddHypOscOn_exp_dyadicHyperbolicDist_sq (α : ℝ) :
    ¬ HasAEDyadicBddHypOscOn α (ball (0 : ℂ) 1)
      (fun z ↦ ENNReal.ofReal (Real.exp (dyadicHyperbolicDist α z 0 ^ 2))) := by
  rintro ⟨L, hL⟩
  rw [hasAEDyadicBddHypOscOnWith_iff, diskArea_restrict_ball] at hL
  rcases hL with ⟨hL0, _, hosc⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (L + 1)
  obtain ⟨z, hzT, hz_osc⟩ := exists_mem_dyadicTopHalf_of_ae (α := α) (n := N) (k := 0) hosc
  obtain ⟨ζ, hζT, hbd⟩ := exists_mem_dyadicTopHalf_of_ae (α := α) (n := 0) (k := 0) hz_osc
  obtain ⟨hzN, _⟩ := eq_dyadicGen_and_dyadicIdx_of_mem_dyadicTopHalf (by positivity) hzT
  obtain ⟨hζ0, _⟩ := eq_dyadicGen_and_dyadicIdx_of_mem_dyadicTopHalf (by norm_num) hζT
  have hlca0 : dyadicLCAGen α z ζ = 0 := by
    have hle := dyadicLCAGen_le_min α z ζ
    rw [← hζ0, min_zero, Nat.le_zero] at hle
    exact hle
  have hdzζ : dyadicHyperbolicDist α z ζ = (N : ℝ) := by
    rw [dyadicHyperbolicDist_def, hlca0, ← hzN, ← hζ0]; simp
  rw [dyadicHyperbolicDist_zero_right, ← hzN, dyadicHyperbolicDist_zero_right, ← hζ0,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    Real.log_exp, Real.log_exp, Nat.cast_zero, zero_pow (by norm_num), sub_zero,
    abs_of_nonneg (sq_nonneg (N : ℝ)), hdzζ] at hbd
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  nlinarith

/-- The weight `z ↦ ENNReal.ofReal (Real.exp (dyadicHyperbolicDist α z 0 ^ 2))` fails pointwise
dyadic bounded hyperbolic oscillation on `ball 0 1` (`\label{prop:dyadic-bho-equivalence}`(iii)). -/
theorem not_hasDyadicBddHypOscOn_exp_dyadicHyperbolicDist_sq (α : ℝ) :
    ¬ HasDyadicBddHypOscOn α (ball (0 : ℂ) 1)
      (fun z ↦ ENNReal.ofReal (Real.exp (dyadicHyperbolicDist α z 0 ^ 2))) := by
  intro ⟨L, hL⟩
  apply not_hasAEDyadicBddHypOscOn_exp_dyadicHyperbolicDist_sq α
  rw [hasDyadicBddHypOscOnWith_iff] at hL
  rcases hL with ⟨hL0, hfin, hosc⟩
  refine ⟨L, ?_⟩
  rw [hasAEDyadicBddHypOscOnWith_iff, diskArea_restrict_ball]
  have hball_ae : ∀ᵐ z ∂diskArea, z ∈ ball (0 : ℂ) 1 :=
    diskArea_restrict_ball ▸ ae_restrict_mem isOpen_ball.measurableSet
  refine ⟨hL0, hball_ae.mono fun z hz ↦ hfin z ⟨hz, hz⟩, ?_⟩
  filter_upwards [hball_ae] with z hz
  filter_upwards [hball_ae] with ζ hζ
  exact hosc z ⟨hz, hz⟩ ζ ⟨hζ, hζ⟩

/-! ### Restricted dyadic weights on unions of dyadic top halves -/

private lemma exists_tile_bounds_of_isUnionOfDyadicTopHalves {α : ℝ} {Ω : Set ℂ} {C : ℝ≥0}
    {w : ℂ → ℝ≥0∞} {G : Set (ℕ × ℕ)} (hG_lt : ∀ p ∈ G, p.2 < 2 ^ p.1)
    (hΩ_eq : Ω = ⋃ p ∈ G, dyadicTopHalf α (1 / 2) p.1 p.2)
    (hw : IsAlmostConstOnTopHalvesWith α Ω C w) :
    ∃ m M : ℕ → ℕ → ℝ≥0∞,
      (∀ n k, (n, k) ∈ G → M n k ≤ (C : ℝ≥0∞) * m n k) ∧
      (∀ n k, (n, k) ∈ G →
        ∀ᵐ u ∂diskArea.restrict (dyadicTopHalf α (1 / 2) n k), m n k ≤ w u ∧ w u ≤ M n k) ∧
      (∀ᵐ z ∂diskArea.restrict Ω,
        z ∈ Ω ∧ 0 < w z ∧ w z < ∞ ∧ (dyadicGen z, dyadicIdx α z) ∈ G ∧
          m (dyadicGen z) (dyadicIdx α z) ≤ w z ∧ w z ≤ M (dyadicGen z) (dyadicIdx α z)) := by
  rw [isAlmostConstOnTopHalvesWith_iff] at hw
  rcases hw with ⟨hC, hfin, halm⟩
  have hΩ_meas : MeasurableSet Ω := by
    rw [hΩ_eq]
    exact MeasurableSet.biUnion (Set.to_countable G) fun _ _ ↦ measurableSet_carlesonTopHalf
  have hbounds : ∀ p : ℕ × ℕ,
      ∃ m M : ℝ≥0∞, (p ∈ G → M ≤ (C : ℝ≥0∞) * m) ∧
        (p ∈ G → ∀ᵐ u ∂diskArea.restrict (dyadicTopHalf α (1 / 2) p.1 p.2),
          m ≤ w u ∧ w u ≤ M) := by
    intro ⟨n, k⟩
    by_cases hp : (n, k) ∈ G
    · have hk : k < 2 ^ n := hG_lt (n, k) hp
      have hT_sub_Ω : dyadicTopHalf α (1 / 2) n k ⊆ Ω := fun _ hx ↦ by
        rw [hΩ_eq]; exact Set.mem_biUnion hp hx
      have hT_sub : dyadicTopHalf α (1 / 2) n k ⊆ dyadicTopHalf α (3 / 4) n k ∩ Ω :=
        Set.subset_inter (dyadicTopHalf_half_subset_three_quarters_self α n k) hT_sub_Ω
      have hle : diskArea.restrict (dyadicTopHalf α (1 / 2) n k) ≤
          diskArea.restrict (dyadicTopHalf α (3 / 4) n k ∩ Ω) :=
        Measure.restrict_mono hT_sub le_rfl
      have hrat : ∀ᵐ z ∂diskArea.restrict (dyadicTopHalf α (1 / 2) n k),
          ∀ᵐ ζ ∂diskArea.restrict (dyadicTopHalf α (1 / 2) n k), w z ≤ (C : ℝ≥0∞) * w ζ :=
        ae_mono hle (by filter_upwards [halm n k hk] with z hz using ae_mono hle hz)
      obtain ⟨m, M, hMCm, hae⟩ := exists_essential_bounds_of_ae_ratio hC hrat
      exact ⟨m, M, fun _ ↦ hMCm, fun _ ↦ hae⟩
    · exact ⟨0, 0, fun h ↦ (hp h).elim, fun h ↦ (hp h).elim⟩
  choose m M hMCm hmM_ae using hbounds
  have hmM_disk : ∀ p : ℕ × ℕ, p ∈ G →
      ∀ᵐ z ∂diskArea, z ∈ dyadicTopHalf α (1 / 2) p.1 p.2 → m p ≤ w z ∧ w z ≤ M p :=
    fun p hp ↦ (ae_restrict_iff' measurableSet_carlesonTopHalf).mp (hmM_ae p hp)
  have hall_pairs : ∀ᵐ z ∂diskArea.restrict Ω,
      ∀ p : ℕ × ℕ, p ∈ G → z ∈ dyadicTopHalf α (1 / 2) p.1 p.2 → m p ≤ w z ∧ w z ≤ M p := by
    refine ae_mono Measure.restrict_le_self ?_
    change ∀ᵐ z ∂diskArea, ∀ p : ℕ × ℕ,
      p ∈ G → z ∈ dyadicTopHalf α (1 / 2) p.1 p.2 → m p ≤ w z ∧ w z ≤ M p
    rw [ae_all_iff]
    intro p
    by_cases hp : p ∈ G
    · filter_upwards [hmM_disk p hp] with z hz _ hzT
      exact hz hzT
    · exact Filter.Eventually.of_forall fun _ hp' ↦ (hp hp').elim
  refine ⟨fun n k ↦ m (n, k), fun n k ↦ M (n, k), fun n k hp ↦ hMCm (n, k) hp,
    fun n k hp ↦ hmM_ae (n, k) hp, ?_⟩
  filter_upwards [ae_restrict_mem hΩ_meas, hfin, hall_pairs] with z hzΩ hzw hzp
  have hz_tile : ∃ p ∈ G, z ∈ dyadicTopHalf α (1 / 2) p.1 p.2 := by
    rw [hΩ_eq] at hzΩ
    simpa only [Set.mem_iUnion₂, exists_prop] using hzΩ
  rcases hz_tile with ⟨⟨n, k⟩, hnkG, hznk⟩
  obtain ⟨rfl, rfl⟩ := eq_dyadicGen_and_dyadicIdx_of_mem_dyadicTopHalf (hG_lt (n, k) hnkG) hznk
  exact ⟨hzΩ, hzw.1, hzw.2, hnkG, hzp (dyadicGen z, dyadicIdx α z) hnkG hznk⟩

private lemma dyadicTopHalf_subset_lca_inter {α : ℝ} {Ω : Set ℂ} {G : Set (ℕ × ℕ)}
    (hΩ_eq : Ω = ⋃ p ∈ G, dyadicTopHalf α (1 / 2) p.1 p.2)
    {n₀ n_i k₀ k_i : ℕ} (hni : n₀ ≤ n_i) (hk_eq : k_i / 2 ^ (n_i - n₀) = k₀)
    (hiG : (n_i, k_i) ∈ G) :
    dyadicTopHalf α (1 / 2) n_i k_i ⊆ dyadicSquare α n₀ k₀ ∩ Ω := by
  intro x hx
  refine ⟨?_, ?_⟩
  · have hsub := (carlesonTopHalf_subset_carlesonSquare (ρ := 1 / 2)).trans
      (dyadicSquare_subset_ancestor α hni k_i)
    rw [hk_eq] at hsub
    exact hsub hx
  · rw [hΩ_eq]; exact Set.mem_biUnion hiG hx

private lemma dyadicSquare_lca_inv_area_le {α : ℝ} {n₀ n_i k₀ k_i : ℕ} (hni : n₀ ≤ n_i) :
    ((4 : ℝ≥0∞) * 4 ^ (n_i - n₀))⁻¹ ≤
      (diskArea (dyadicSquare α n₀ k₀))⁻¹ * diskArea (dyadicTopHalf α (1 / 2) n_i k_i) := by
  have hS₀_pos : 0 < diskArea (dyadicSquare α n₀ k₀) :=
    diskArea_carlesonSquare_pos (by positivity) (pow_le_one₀ (by positivity) (by norm_num))
  have hS₀_ne_top : diskArea (dyadicSquare α n₀ k₀) ≠ ∞ := measure_ne_top _ _
  have h3 := diskArea_dyadicSquare_le_four_mul_topHalf α (k₀ := k₀) (k_i := k_i) hni
  have hfac_ne0 : (4 : ℝ≥0∞) * 4 ^ (n_i - n₀) ≠ 0 := by positivity
  have hfac_ne_top : (4 : ℝ≥0∞) * 4 ^ (n_i - n₀) ≠ ∞ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (by norm_num))
  calc ((4 : ℝ≥0∞) * 4 ^ (n_i - n₀))⁻¹
      = ((4 : ℝ≥0∞) * 4 ^ (n_i - n₀))⁻¹ *
          ((diskArea (dyadicSquare α n₀ k₀))⁻¹ * diskArea (dyadicSquare α n₀ k₀)) := by
          rw [ENNReal.inv_mul_cancel hS₀_pos.ne' hS₀_ne_top, mul_one]
    _ ≤ ((4 : ℝ≥0∞) * 4 ^ (n_i - n₀))⁻¹ * ((diskArea (dyadicSquare α n₀ k₀))⁻¹ *
          ((4 : ℝ≥0∞) * 4 ^ (n_i - n₀) * diskArea (dyadicTopHalf α (1 / 2) n_i k_i))) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl h3)
    _ = (((4 : ℝ≥0∞) * 4 ^ (n_i - n₀))⁻¹ * ((4 : ℝ≥0∞) * 4 ^ (n_i - n₀))) *
          ((diskArea (dyadicSquare α n₀ k₀))⁻¹ * diskArea (dyadicTopHalf α (1 / 2) n_i k_i)) := by
          ring
    _ = (diskArea (dyadicSquare α n₀ k₀))⁻¹ * diskArea (dyadicTopHalf α (1 / 2) n_i k_i) := by
          rw [ENNReal.inv_mul_cancel hfac_ne0 hfac_ne_top, one_mul]

private lemma lca_idx_lt_two_pow {n₀ n₁ k₁ : ℕ} (hn₀1 : n₀ ≤ n₁) (hk₁ : k₁ < 2 ^ n₁) :
    k₁ / 2 ^ (n₁ - n₀) < 2 ^ n₀ := by
  have hpow : 2 ^ n₁ = 2 ^ n₀ * 2 ^ (n₁ - n₀) := by
    rw [← pow_add, Nat.add_sub_cancel' hn₀1]
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← hpow]; exact hk₁

private lemma lintegral_dyadicSquare_lca_ge {α : ℝ} {Ω : Set ℂ} {C : ℝ≥0} {w : ℂ → ℝ≥0∞}
    {G : Set (ℕ × ℕ)} (hΩ_eq : Ω = ⋃ p ∈ G, dyadicTopHalf α (1 / 2) p.1 p.2)
    {m M : ℕ → ℕ → ℝ≥0∞} (hMCm : ∀ n k, (n, k) ∈ G → M n k ≤ (C : ℝ≥0∞) * m n k)
    (hmM_ae : ∀ n k, (n, k) ∈ G →
      ∀ᵐ u ∂diskArea.restrict (dyadicTopHalf α (1 / 2) n k), m n k ≤ w u ∧ w u ≤ M n k)
    {u : ℂ} {n₀ : ℕ} (hn₀1 : n₀ ≤ dyadicGen u)
    (huG : (dyadicGen u, dyadicIdx α u) ∈ G)
    (hu_le : w u ≤ M (dyadicGen u) (dyadicIdx α u)) :
    w u * diskArea (dyadicTopHalf α (1 / 2) (dyadicGen u) (dyadicIdx α u)) ≤
      (C : ℝ≥0∞) *
        ∫⁻ x in dyadicSquare α n₀ (dyadicIdx α u / 2 ^ (dyadicGen u - n₀)) ∩ Ω, w x ∂diskArea := by
  let n₁ := dyadicGen u
  let k₁ := dyadicIdx α u
  let T₁ := dyadicTopHalf α (1 / 2) n₁ k₁
  let S₀ := dyadicSquare α n₀ (k₁ / 2 ^ (n₁ - n₀))
  have hT₁_sub_S₀ : T₁ ⊆ S₀ ∩ Ω := dyadicTopHalf_subset_lca_inter hΩ_eq hn₀1 rfl huG
  have hm_int : m n₁ k₁ * diskArea T₁ ≤ ∫⁻ x in S₀ ∩ Ω, w x ∂diskArea := by
    calc m n₁ k₁ * diskArea T₁
        = ∫⁻ _ in T₁, m n₁ k₁ ∂diskArea := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ x in T₁, w x ∂diskArea :=
          lintegral_mono_ae ((hmM_ae n₁ k₁ huG).mono fun _ hx ↦ hx.1)
      _ ≤ ∫⁻ x in S₀ ∩ Ω, w x ∂diskArea := lintegral_mono_set hT₁_sub_S₀
  calc w u * diskArea T₁
      ≤ M n₁ k₁ * diskArea T₁ := mul_le_mul' hu_le le_rfl
    _ ≤ ((C : ℝ≥0∞) * m n₁ k₁) * diskArea T₁ := mul_le_mul' (hMCm n₁ k₁ huG) le_rfl
    _ = (C : ℝ≥0∞) * (m n₁ k₁ * diskArea T₁) := mul_assoc _ _ _
    _ ≤ (C : ℝ≥0∞) * ∫⁻ x in S₀ ∩ Ω, w x ∂diskArea := mul_le_mul' le_rfl hm_int

private lemma hasAEDyadicBddHypOscOn_of_ae_mul_exp {α : ℝ} {Ω : Set ℂ} {w : ℂ → ℝ≥0∞}
    {Q : ℂ → Prop} (hQ : ∀ᵐ z ∂diskArea.restrict Ω, Q z)
    (hQ_fin : ∀ z, Q z → 0 < w z ∧ w z < ∞) {M₀ c : ℝ} (hM₀ : 1 ≤ M₀)
    (hbound : ∀ u v, Q u → Q v →
      w u ≤ ENNReal.ofReal M₀ * ENNReal.ofReal (Real.exp (c * dyadicHyperbolicDist α u v)) *
        w v) :
    HasAEDyadicBddHypOscOn α Ω w := by
  let L : ℝ := max (Real.log M₀) c
  have hL0 : 0 ≤ L := le_trans (Real.log_nonneg hM₀) (le_max_left _ _)
  refine ⟨L, ?_⟩
  rw [hasAEDyadicBddHypOscOnWith_iff]
  refine ⟨hL0, hQ.mono fun z hz ↦ hQ_fin z hz, ?_⟩
  filter_upwards [hQ] with z hz
  filter_upwards [hQ] with ζ hζ
  have h1 := hbound z ζ hz hζ
  have h2 := hbound ζ z hζ hz
  rw [dyadicHyperbolicDist_comm α ζ z] at h2
  have hbd := abs_log_sub_log_le_of_mul_pow_le
    (hQ_fin z hz).1 (hQ_fin z hz).2 (hQ_fin ζ hζ).1 (hQ_fin ζ hζ).2 hM₀ h1 h2
  refine hbd.trans ?_
  have hd : 0 ≤ dyadicHyperbolicDist α z ζ := dyadicHyperbolicDist_nonneg α z ζ
  calc Real.log M₀ + c * dyadicHyperbolicDist α z ζ
      ≤ L + L * dyadicHyperbolicDist α z ζ :=
        add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right (le_max_right _ _) hd)
    _ = L * (1 + dyadicHyperbolicDist α z ζ) := by ring

/-- A restricted dyadic $B_{1,\mathcal{D}(\alpha),\Omega}$ weight on a union `Ω` of dyadic top
halves that is almost constant on $3/4$-top halves has almost-everywhere dyadic bounded hyperbolic
oscillation on `Ω` (`\label{lem:34vsbddosc}`, case $p = 1$). -/
theorem IsDyadicBekolleBonamiB1.hasAEDyadicBddHypOscOn {α : ℝ} {Ω : Set ℂ} {w : ℂ → ℝ≥0∞}
    (hΩ : IsUnionOfDyadicTopHalves α Ω) (hwB1 : IsDyadicBekolleBonamiB1 α Ω w)
    (hw_const : IsAlmostConstOnTopHalves α Ω w) :
    HasAEDyadicBddHypOscOn α Ω w := by
  rw [isUnionOfDyadicTopHalves_iff] at hΩ
  rcases hΩ with ⟨G, hG_lt, hΩ_eq⟩
  rw [isDyadicBekolleBonamiB1_iff] at hwB1
  rcases hwB1 with ⟨_, _, K, hK⟩
  rw [isAlmostConstOnTopHalves_iff] at hw_const
  rcases hw_const with ⟨C, hwC⟩
  have hC : 1 ≤ C := by rw [isAlmostConstOnTopHalvesWith_iff] at hwC; exact hwC.1
  obtain ⟨m, M, hMCm, hmM_ae, hgood⟩ :=
    exists_tile_bounds_of_isUnionOfDyadicTopHalves hG_lt hΩ_eq hwC
  let M₀ : ℝ := max 1 (4 * (C : ℝ) * (K : ℝ))
  refine hasAEDyadicBddHypOscOn_of_ae_mul_exp (M₀ := M₀) (c := Real.log 4) (hgood.and hK)
    (fun _ hz ↦ ⟨hz.1.2.1, hz.1.2.2.1⟩) (le_max_left _ _) ?_
  rintro u v ⟨⟨_, _, _, huG, _, hu_le⟩, _⟩ ⟨⟨hvΩ, _, _, _, _, _⟩, hv_max⟩
  let n₁ := dyadicGen u
  let k₁ := dyadicIdx α u
  let n₀ := dyadicLCAGen α u v
  let k₀ := k₁ / 2 ^ (n₁ - n₀)
  have hn₀1 : n₀ ≤ n₁ := (dyadicLCAGen_le_min α u v).trans (min_le_left _ _)
  have hn₀2 : n₀ ≤ dyadicGen v := (dyadicLCAGen_le_min α u v).trans (min_le_right _ _)
  have hk₀ : k₀ < 2 ^ n₀ := lca_idx_lt_two_pow hn₀1 (hG_lt _ huG)
  let T₁ := dyadicTopHalf α (1 / 2) n₁ k₁
  let S₀ := dyadicSquare α n₀ k₀
  have hT₁_pos : 0 < diskArea T₁ :=
    diskArea_dyadicTopHalf_pos α (by norm_num) (by norm_num) n₁ k₁
  have hT₁_ne_top : diskArea T₁ ≠ ∞ := measure_ne_top _ _
  have hv_ball : v ∈ ball (0 : ℂ) 1 := by
    obtain ⟨_, _, hvT⟩ := by simpa only [hΩ_eq, Set.mem_iUnion₂, exists_prop] using hvΩ
    exact hvT.1
  have hv_S₀ : v ∈ S₀ ∩ Ω := by
    refine ⟨?_, hvΩ⟩
    have hvT₂ := mem_dyadicTopHalf_dyadicGen_dyadicIdx α hv_ball
    have hsub₂ := (carlesonTopHalf_subset_carlesonSquare (ρ := 1 / 2)).trans
      (dyadicSquare_subset_ancestor α hn₀2 (dyadicIdx α v))
    rw [← dyadicLCAGen_spec α u v] at hsub₂; exact hsub₂ hvT₂
  have hmax_S₀ : (diskArea S₀)⁻¹ * ∫⁻ x in S₀ ∩ Ω, w x ∂diskArea ≤ (K : ℝ≥0∞) * w v := by
    refine le_trans ?_ hv_max
    rw [dyadicBekolleBonamiMaximal_def]
    exact le_iSup₂_of_le n₀ k₀ (le_iSup₂_of_le hk₀ hv_S₀ le_rfl)
  have hwu_mul := lintegral_dyadicSquare_lca_ge hΩ_eq hMCm hmM_ae hn₀1 huG hu_le
  have harea := diskArea_dyadicSquare_le_four_mul_topHalf α (k₀ := k₀) (k_i := k₁) hn₀1
  have hS₀_pos : 0 < diskArea S₀ :=
    diskArea_carlesonSquare_pos (by positivity) (pow_le_one₀ (by positivity) (by norm_num))
  have hS₀_ne_top : diskArea S₀ ≠ ∞ := measure_ne_top _ _
  have hwu_fin : w u * diskArea T₁ ≤
      (4 * (C : ℝ≥0∞) * (K : ℝ≥0∞) * 4 ^ (n₁ - n₀) * w v) * diskArea T₁ := by
    calc w u * diskArea T₁
        ≤ (C : ℝ≥0∞) * ∫⁻ x in S₀ ∩ Ω, w x ∂diskArea := hwu_mul
      _ = (C : ℝ≥0∞) * (diskArea S₀ * ((diskArea S₀)⁻¹ *
            ∫⁻ x in S₀ ∩ Ω, w x ∂diskArea)) := by
          rw [← mul_assoc (diskArea S₀), ENNReal.mul_inv_cancel hS₀_pos.ne' hS₀_ne_top, one_mul]
      _ ≤ (C : ℝ≥0∞) * (diskArea S₀ * ((K : ℝ≥0∞) * w v)) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hmax_S₀)
      _ ≤ (C : ℝ≥0∞) * (4 * 4 ^ (n₁ - n₀) * diskArea T₁ * ((K : ℝ≥0∞) * w v)) :=
          mul_le_mul' le_rfl (mul_le_mul' harea le_rfl)
      _ = (4 * (C : ℝ≥0∞) * (K : ℝ≥0∞) * 4 ^ (n₁ - n₀) * w v) * diskArea T₁ := by ring
  have hwu_le := (ENNReal.mul_le_mul_iff_left hT₁_pos.ne' hT₁_ne_top).mp hwu_fin
  have h4_le : (4 : ℝ≥0∞) ^ (n₁ - n₀) ≤ (4 : ℝ≥0∞) ^ (max n₁ (dyadicGen v) - n₀) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hM₀_coe : 4 * (C : ℝ≥0∞) * (K : ℝ≥0∞) ≤ ENNReal.ofReal M₀ := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hexp_eq : (4 : ℝ≥0∞) ^ (max n₁ (dyadicGen v) - n₀) =
      ENNReal.ofReal (Real.exp (Real.log 4 * dyadicHyperbolicDist α u v)) := by
    rw [dyadicHyperbolicDist_def, mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num),
      ENNReal.ofReal_pow (by norm_num)]
    norm_num; rfl
  calc w u ≤ 4 * (C : ℝ≥0∞) * (K : ℝ≥0∞) * 4 ^ (n₁ - n₀) * w v := hwu_le
    _ ≤ ENNReal.ofReal M₀ * (4 : ℝ≥0∞) ^ (max n₁ (dyadicGen v) - n₀) * w v :=
        mul_le_mul' (mul_le_mul' hM₀_coe h4_le) le_rfl
    _ = ENNReal.ofReal M₀ * ENNReal.ofReal (Real.exp (Real.log 4 *
          dyadicHyperbolicDist α u v)) * w v := by rw [hexp_eq]

/-- A restricted dyadic $B_{p,\mathcal{D}(\alpha),\Omega}$ weight (`1 < p`) on a union `Ω` of
dyadic top halves that is almost constant on $3/4$-top halves has almost-everywhere dyadic bounded
hyperbolic oscillation on `Ω` (`\label{lem:34vsbddosc}`, case $1 < p$). -/
theorem IsDyadicBekolleBonamiBp.hasAEDyadicBddHypOscOn {α : ℝ} {Ω : Set ℂ} {p : ℝ}
    {w : ℂ → ℝ≥0∞} (hΩ : IsUnionOfDyadicTopHalves α Ω)
    (hwBp : IsDyadicBekolleBonamiBp α Ω p w) (hw_const : IsAlmostConstOnTopHalves α Ω w) :
    HasAEDyadicBddHypOscOn α Ω w := by
  rw [isUnionOfDyadicTopHalves_iff] at hΩ
  rcases hΩ with ⟨G, hG_lt, hΩ_eq⟩
  rw [isDyadicBekolleBonamiBp_iff] at hwBp
  rcases hwBp with ⟨hp1, _, _, hchar⟩
  rw [isAlmostConstOnTopHalves_iff] at hw_const
  rcases hw_const with ⟨C, hwC⟩
  have hC : 1 ≤ C := by rw [isAlmostConstOnTopHalvesWith_iff] at hwC; exact hwC.1
  obtain ⟨m, M, hMCm, hmM_ae, hgood⟩ :=
    exists_tile_bounds_of_isUnionOfDyadicTopHalves hG_lt hΩ_eq hwC
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hp_nonneg : 0 ≤ p := by linarith
  let A : ℝ≥0∞ := dyadicBekolleBonamiChar α Ω p w
  let M₁ : ℝ≥0∞ := (C : ℝ≥0∞) ^ 2 * A * (4 : ℝ≥0∞) ^ p
  have hM₁_ne_top : M₁ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hchar.ne)
      (ENNReal.rpow_lt_top_of_nonneg hp_nonneg (by norm_num)).ne
  let M₀ : ℝ := max 1 M₁.toReal
  refine hasAEDyadicBddHypOscOn_of_ae_mul_exp (M₀ := M₀) (c := p * Real.log 4) hgood
    (fun _ hz ↦ ⟨hz.2.1, hz.2.2.1⟩) (le_max_left _ _) ?_
  rintro u v ⟨_, _, _, huG, _, hu_le⟩ ⟨_, hv0, hvtop, hvG, hv_ge, _⟩
  let n₁ := dyadicGen u
  let k₁ := dyadicIdx α u
  let n₂ := dyadicGen v
  let k₂ := dyadicIdx α v
  let n₀ := dyadicLCAGen α u v
  let k₀ := k₁ / 2 ^ (n₁ - n₀)
  have hn₀1 : n₀ ≤ n₁ := (dyadicLCAGen_le_min α u v).trans (min_le_left _ _)
  have hn₀2 : n₀ ≤ n₂ := (dyadicLCAGen_le_min α u v).trans (min_le_right _ _)
  have hk₀ : k₀ < 2 ^ n₀ := lca_idx_lt_two_pow hn₀1 (hG_lt _ huG)
  let T₁ := dyadicTopHalf α (1 / 2) n₁ k₁
  let T₂ := dyadicTopHalf α (1 / 2) n₂ k₂
  let S₀ := dyadicSquare α n₀ k₀
  have hT₂_sub_S₀ : T₂ ⊆ S₀ ∩ Ω :=
    dyadicTopHalf_subset_lca_inter hΩ_eq hn₀2 (dyadicLCAGen_spec α u v).symm hvG
  have hwu_mul : w u * ((diskArea S₀)⁻¹ * diskArea T₁) ≤
      (C : ℝ≥0∞) * ((diskArea S₀)⁻¹ * ∫⁻ x in S₀ ∩ Ω, w x ∂diskArea) := by
    calc w u * ((diskArea S₀)⁻¹ * diskArea T₁)
        = (diskArea S₀)⁻¹ * (w u * diskArea T₁) := by ring
      _ ≤ (diskArea S₀)⁻¹ * ((C : ℝ≥0∞) * ∫⁻ x in S₀ ∩ Ω, w x ∂diskArea) :=
          mul_le_mul' le_rfl (lintegral_dyadicSquare_lca_ge hΩ_eq hMCm hmM_ae hn₀1 huG hu_le)
      _ = (C : ℝ≥0∞) * ((diskArea S₀)⁻¹ * ∫⁻ x in S₀ ∩ Ω, w x ∂diskArea) := by ring
  let q : ℝ := -1 / (p - 1)
  have hq_neg : q < 0 := div_neg_of_neg_of_pos (by norm_num) hp_sub
  have hq_int : ((C : ℝ≥0∞) * w v) ^ q * diskArea T₂ ≤ ∫⁻ y in S₀ ∩ Ω, w y ^ q ∂diskArea := by
    have hae_le : ∀ᵐ y ∂diskArea.restrict T₂, ((C : ℝ≥0∞) * w v) ^ q ≤ w y ^ q := by
      filter_upwards [hmM_ae n₂ k₂ hvG] with y hy
      have hwy : w y ≤ (C : ℝ≥0∞) * w v :=
        hy.2.trans ((hMCm n₂ k₂ hvG).trans (mul_le_mul' le_rfl hv_ge))
      have hpos : w y ^ (-q) ≤ ((C : ℝ≥0∞) * w v) ^ (-q) :=
        ENNReal.rpow_le_rpow hwy (neg_nonneg.mpr hq_neg.le)
      simpa only [← ENNReal.rpow_neg, neg_neg] using ENNReal.inv_le_inv.mpr hpos
    calc ((C : ℝ≥0∞) * w v) ^ q * diskArea T₂
        = ∫⁻ _ in T₂, ((C : ℝ≥0∞) * w v) ^ q ∂diskArea := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ y in T₂, w y ^ q ∂diskArea := lintegral_mono_ae hae_le
      _ ≤ ∫⁻ y in S₀ ∩ Ω, w y ^ q ∂diskArea := lintegral_mono_set hT₂_sub_S₀
  have hC0 : (C : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (zero_lt_one.trans_le hC).ne'
  have hCwv_0 : (C : ℝ≥0∞) * w v ≠ 0 := mul_ne_zero hC0 hv0.ne'
  have hCwv_top : (C : ℝ≥0∞) * w v ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top hvtop.ne
  have hwv_mul : ((C : ℝ≥0∞) * w v)⁻¹ * ((diskArea S₀)⁻¹ * diskArea T₂) ^ (p - 1) ≤
      ((diskArea S₀)⁻¹ * ∫⁻ y in S₀ ∩ Ω, w y ^ q ∂diskArea) ^ (p - 1) := by
    have hinv_rpow : (((C : ℝ≥0∞) * w v) ^ q * ((diskArea S₀)⁻¹ * diskArea T₂)) ^ (p - 1) =
        ((C : ℝ≥0∞) * w v)⁻¹ * ((diskArea S₀)⁻¹ * diskArea T₂) ^ (p - 1) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp_sub.le, ← ENNReal.rpow_mul,
        show q * (p - 1) = -1 by dsimp [q]; field_simp, ENNReal.rpow_neg_one]
    rw [← hinv_rpow]
    refine ENNReal.rpow_le_rpow ?_ hp_sub.le
    calc ((C : ℝ≥0∞) * w v) ^ q * ((diskArea S₀)⁻¹ * diskArea T₂)
        = (diskArea S₀)⁻¹ * (((C : ℝ≥0∞) * w v) ^ q * diskArea T₂) := by ring
      _ ≤ (diskArea S₀)⁻¹ * ∫⁻ y in S₀ ∩ Ω, w y ^ q ∂diskArea := mul_le_mul' le_rfl hq_int
  have hchar_le : ((diskArea S₀)⁻¹ * ∫⁻ x in S₀ ∩ Ω, w x ∂diskArea) *
      ((diskArea S₀)⁻¹ * ∫⁻ y in S₀ ∩ Ω, w y ^ q ∂diskArea) ^ (p - 1) ≤ A := by
    dsimp [A]; rw [dyadicBekolleBonamiChar_def]
    exact le_iSup₂_of_le n₀ k₀ (le_iSup_of_le hk₀ le_rfl)
  have hr1 := dyadicSquare_lca_inv_area_le (α := α) (k₀ := k₀) (k_i := k₁) hn₀1
  have hr2 := ENNReal.rpow_le_rpow
    (dyadicSquare_lca_inv_area_le (α := α) (k₀ := k₀) (k_i := k₂) hn₀2) hp_sub.le
  have hprod_area : (w u * ((4 : ℝ≥0∞) * 4 ^ (n₁ - n₀))⁻¹) *
      (((C : ℝ≥0∞) * w v)⁻¹ * (((4 : ℝ≥0∞) * 4 ^ (n₂ - n₀))⁻¹) ^ (p - 1)) ≤
      (C : ℝ≥0∞) * A := by
    calc (w u * ((4 : ℝ≥0∞) * 4 ^ (n₁ - n₀))⁻¹) *
          (((C : ℝ≥0∞) * w v)⁻¹ * (((4 : ℝ≥0∞) * 4 ^ (n₂ - n₀))⁻¹) ^ (p - 1))
        ≤ (w u * ((diskArea S₀)⁻¹ * diskArea T₁)) *
            (((C : ℝ≥0∞) * w v)⁻¹ * ((diskArea S₀)⁻¹ * diskArea T₂) ^ (p - 1)) :=
            mul_le_mul' (mul_le_mul' le_rfl hr1) (mul_le_mul' le_rfl hr2)
      _ ≤ ((C : ℝ≥0∞) * ((diskArea S₀)⁻¹ * ∫⁻ x in S₀ ∩ Ω, w x ∂diskArea)) *
            ((diskArea S₀)⁻¹ * ∫⁻ y in S₀ ∩ Ω, w y ^ q ∂diskArea) ^ (p - 1) :=
            mul_le_mul' hwu_mul hwv_mul
      _ = (C : ℝ≥0∞) * (((diskArea S₀)⁻¹ * ∫⁻ x in S₀ ∩ Ω, w x ∂diskArea) *
            ((diskArea S₀)⁻¹ * ∫⁻ y in S₀ ∩ Ω, w y ^ q ∂diskArea) ^ (p - 1)) := by ring
      _ ≤ (C : ℝ≥0∞) * A := mul_le_mul' le_rfl hchar_le
  let f₁ : ℝ≥0∞ := 4 * 4 ^ (n₁ - n₀)
  let f₂ : ℝ≥0∞ := (4 * 4 ^ (n₂ - n₀)) ^ (p - 1)
  have hf₁_0 : f₁ ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))
  have hf₁_top : f₁ ≠ ∞ := ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (by norm_num))
  have hf₂_0 : f₂ ≠ 0 := (ENNReal.rpow_pos (by positivity)
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (by norm_num)))).ne'
  have hf₂_top : f₂ ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg hp_sub.le
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (by norm_num)))).ne
  have hwu_final : w u ≤ ((C : ℝ≥0∞) ^ 2 * A * (f₁ * f₂)) * w v := by
    calc w u
        = w u * (f₁⁻¹ * f₁) *
            (((C : ℝ≥0∞) * w v)⁻¹ * ((C : ℝ≥0∞) * w v)) * (f₂⁻¹ * f₂) := by
          rw [ENNReal.inv_mul_cancel hf₁_0 hf₁_top, ENNReal.inv_mul_cancel hCwv_0 hCwv_top,
            ENNReal.inv_mul_cancel hf₂_0 hf₂_top, mul_one, mul_one, mul_one]
      _ = ((w u * f₁⁻¹) * ((C : ℝ≥0∞) * w v)⁻¹ * f₂⁻¹) *
            ((C : ℝ≥0∞) * w v * (f₁ * f₂)) := by ring
      _ ≤ ((C : ℝ≥0∞) * A) * ((C : ℝ≥0∞) * w v * (f₁ * f₂)) :=
          mul_le_mul' (by simpa only [f₁, f₂, ENNReal.inv_rpow, mul_assoc] using hprod_area) le_rfl
      _ = ((C : ℝ≥0∞) ^ 2 * A * (f₁ * f₂)) * w v := by ring
  let d : ℕ := max n₁ n₂ - n₀
  have h4_bd : f₁ * f₂ ≤ (4 : ℝ≥0∞) ^ p * (4 : ℝ≥0∞) ^ (p * (d : ℝ)) := by
    have ha1 : f₁ ≤ (4 : ℝ≥0∞) * 4 ^ d :=
      mul_le_mul' le_rfl (pow_le_pow_right₀ (by norm_num) (by omega))
    have ha2 : f₂ ≤ ((4 : ℝ≥0∞) * 4 ^ d) ^ (p - 1) := ENNReal.rpow_le_rpow
      (mul_le_mul' le_rfl (pow_le_pow_right₀ (by norm_num) (by omega))) hp_sub.le
    calc f₁ * f₂
        ≤ ((4 : ℝ≥0∞) * 4 ^ d) ^ (1 : ℝ) * ((4 : ℝ≥0∞) * 4 ^ d) ^ (p - 1) := by
          simpa only [ENNReal.rpow_one] using mul_le_mul' ha1 ha2
      _ = ((4 : ℝ≥0∞) * 4 ^ d) ^ p := by
          rw [← ENNReal.rpow_add _ _ (by positivity)
            (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (by norm_num))), add_sub_cancel]
      _ = (4 : ℝ≥0∞) ^ p * (4 : ℝ≥0∞) ^ (p * (d : ℝ)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp_nonneg, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
            mul_comm (d : ℝ) p]
  have hM₁_le : M₁ ≤ ENNReal.ofReal M₀ := by
    rw [← ENNReal.ofReal_toReal hM₁_ne_top]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hexp_eq : (4 : ℝ≥0∞) ^ (p * (d : ℝ)) =
      ENNReal.ofReal (Real.exp (p * Real.log 4 * dyadicHyperbolicDist α u v)) := by
    rw [dyadicHyperbolicDist_def,
      show p * Real.log 4 * (d : ℝ) = Real.log 4 * (p * (d : ℝ)) by ring,
      ← Real.rpow_def_of_pos (by norm_num),
      ← ENNReal.ofReal_rpow_of_nonneg (by norm_num) (mul_nonneg hp_nonneg (Nat.cast_nonneg _))]
    norm_num
  calc w u ≤ ((C : ℝ≥0∞) ^ 2 * A * (f₁ * f₂)) * w v := hwu_final
    _ ≤ ((C : ℝ≥0∞) ^ 2 * A * ((4 : ℝ≥0∞) ^ p * (4 : ℝ≥0∞) ^ (p * (d : ℝ)))) * w v :=
        mul_le_mul' (mul_le_mul' le_rfl h4_bd) le_rfl
    _ = M₁ * (4 : ℝ≥0∞) ^ (p * (d : ℝ)) * w v := by dsimp [M₁]; ring
    _ ≤ ENNReal.ofReal M₀ * ENNReal.ofReal (Real.exp (p * Real.log 4 *
          dyadicHyperbolicDist α u v)) * w v := by
        rw [hexp_eq]; exact mul_le_mul' (mul_le_mul' hM₁_le le_rfl) le_rfl

/-- A restricted dyadic $B_{p,\mathcal{D}(\alpha),\Omega}$ weight (`1 ≤ p`) on a union `Ω` of
dyadic top halves that is almost constant on $3/4$-top halves has almost-everywhere dyadic bounded
hyperbolic oscillation on `Ω` (`\label{lem:34vsbddosc}`). -/
theorem IsDyadicBekolleBonami.hasAEDyadicBddHypOscOn {α : ℝ} {Ω : Set ℂ} {p : ℝ}
    {w : ℂ → ℝ≥0∞} (hΩ : IsUnionOfDyadicTopHalves α Ω)
    (hw : IsDyadicBekolleBonami α Ω p w) (hw_const : IsAlmostConstOnTopHalves α Ω w) :
    HasAEDyadicBddHypOscOn α Ω w := by
  rw [isDyadicBekolleBonami_def] at hw
  rcases hw with ⟨_, hcases⟩
  split_ifs at hcases with hp1
  · exact hcases.hasAEDyadicBddHypOscOn hΩ hw_const
  · exact hcases.hasAEDyadicBddHypOscOn hΩ hw_const

/-- On a union `Ω` of dyadic top halves, a restricted dyadic $B_{p,\mathcal{D}(\alpha),\Omega}$
weight (`1 ≤ p`) has almost-everywhere dyadic bounded hyperbolic oscillation if and only if it is
almost constant on $3/4$-top halves (`\label{lem:34vsbddosc}`). -/
theorem IsDyadicBekolleBonami.hasAEDyadicBddHypOscOn_iff_isAlmostConstOnTopHalves {α : ℝ}
    {Ω : Set ℂ} {p : ℝ} {w : ℂ → ℝ≥0∞} (hΩ : IsUnionOfDyadicTopHalves α Ω)
    (hw : IsDyadicBekolleBonami α Ω p w) :
    HasAEDyadicBddHypOscOn α Ω w ↔ IsAlmostConstOnTopHalves α Ω w :=
  ⟨HasAEDyadicBddHypOscOn.isAlmostConstOnTopHalves, hw.hasAEDyadicBddHypOscOn hΩ⟩

end Complex
