module

public import PaperLib.Analysis.Approximation.WeightedSequenceApprox
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Rearrangement

/-!
# Best $m$-Term Sequence Approximation of Weighted Sequence Balls

This module establishes the exact worst-case best $m$-term approximation errors
$e_m(\Psi_{\ell^q})_{\ell^p}$ of weighted sequence balls across all exponent regimes on countably
infinite index sets, formalizing the nonlinear $m$-term approximation theorems of Stepanets and
Nguyen--Nguyen together with a concrete non-vacuity witness on $\mathbb{Z}$.

## Main declarations

* `Approximation.bestNTermSeqClassError_of_le`: exact best $m$-term error of `weightedSeqBall q Ψ`
  when $0 < q \le p < \infty$.
* `Approximation.exists_balancingIndex`: existence and uniqueness of the balancing index $l_m > m$
  in the regime $0 < p < q < \infty$.
* `Approximation.bestNTermSeqClassError_of_lt`,
  `Approximation.bestNTermSeqClassError_zero_of_lt`: exact balancing-index formulas for the best
  $m$-term error of `weightedSeqBall q Ψ` when $0 < p < q < \infty$.
* `Approximation.bestNTermSeqClassError_top_of_lt`,
  `Approximation.bestNTermSeqClassError_top_of_gt`,
  `Approximation.bestNTermSeqClassError_top_top`: best $m$-term errors in the $\ell^\infty$ regimes.
* `Approximation.dyadicIntWeight` and evaluation theorems: non-vacuity witness $\Psi_k = 2^{-|k|}$
  on $\mathbb{Z}$.
-/

public section

open Filter Finset Topology
open scoped ENNReal NNReal

namespace Approximation

/-! ### 1. Auxiliary Concavity, Abel Summation, and Prefix-Tail Helpers -/

private lemma lt_exponent_props {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hpq : p < q) (hq : q ≠ ∞) :
    p ≠ ∞ ∧ q ≠ 0 ∧ 0 < p.toReal ∧ 0 < q.toReal ∧ p.toReal < q.toReal := by
  have hp : p ≠ ∞ := ne_of_lt (lt_of_lt_of_le hpq le_top)
  have hq0 : q ≠ 0 := ne_of_gt (lt_of_le_of_lt bot_le hpq)
  exact ⟨hp, hq0, ENNReal.toReal_pos hp0 hp, ENNReal.toReal_pos hq0 hq,
    (ENNReal.toReal_lt_toReal hp hq).mpr hpq⟩

private lemma weight_rearr_props {ι : Type*} [Infinite ι]
    {Ψ : ι → ℂ} (hΨ_lim : Tendsto (fun i ↦ ‖Ψ i‖) cofinite (𝓝 0)) (hΨ_ne : ∀ i, Ψ i ≠ 0) :
    (∀ j, 0 < seqDecreasingRearrangement Ψ j) ∧ Antitone (seqDecreasingRearrangement Ψ) ∧
      ∃ σ : ℕ ≃ ι, ∀ n, ‖Ψ (σ n)‖ = seqDecreasingRearrangement Ψ n := by
  have hΨ_bdd := hΨ_lim.bddAbove_range_of_cofinite
  exact ⟨seqDecreasingRearrangement_pos hΨ_bdd hΨ_ne,
    antitone_seqDecreasingRearrangement hΨ_bdd, exists_enum_nonzero_weight hΨ_lim hΨ_ne⟩

private theorem rpow_neg_mul_mul_rpow {a u q : ℝ} (ha : 0 < a) (hu : 0 ≤ u) :
    a ^ (-q) * (a * u) ^ q = u ^ q := by
  rw [Real.mul_rpow ha.le hu, ← mul_assoc, ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero,
    one_mul]

private theorem rpow_div_rpow_cancel {x a b : ℝ} (hx : 0 ≤ x) (ha : a ≠ 0) (hb : b ≠ 0) :
    (x ^ (a / b)) ^ (b / a) = x := by
  rw [← Real.rpow_mul hx, div_mul_div_cancel₀ hb, div_self ha, Real.rpow_one]

private theorem ofReal_rpow_one_div_cancel {x p : ℝ} (hx : 0 ≤ x) (hp : 0 < p) :
    ENNReal.ofReal (x ^ p) ^ (1 / p) = ENNReal.ofReal x := by
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hx _) (by positivity),
    ← Real.rpow_mul hx, mul_one_div_cancel hp.ne', Real.rpow_one]

private theorem ennreal_sum_add_tsum_nat_add (f : ℕ → ℝ≥0∞) (k : ℕ) :
    (∑ i ∈ Finset.range k, f i) + ∑' i, f (k + i) = ∑' i, f i := by
  have h1 : ∑' n, (if n < k then f n else 0) = ∑ i ∈ Finset.range k, f i := by
    rw [tsum_eq_sum (s := Finset.range k) fun n hn ↦ by simp [by simpa using hn]]
    exact Finset.sum_congr rfl fun n hn ↦ by simp [Finset.mem_range.mp hn]
  have h2 : ∑' n, (if n < k then 0 else f n) = ∑' i, f (k + i) := by
    have hsupp : Function.support (fun n ↦ if n < k then (0 : ℝ≥0∞) else f n) ⊆
        Set.range (fun i ↦ k + i) := fun n hn ↦ by
      by_contra hnot; have hlt : n < k := by
        by_contra hge; exact hnot ⟨n - k, Nat.add_sub_of_le (Nat.not_lt.mp hge)⟩
      simp [hlt] at hn
    rw [← tsum_subtype_eq_of_support_subset hsupp]
    let e : ℕ ≃ Set.range (fun i ↦ k + i) := Equiv.ofInjective _ (add_right_injective k)
    rw [← e.tsum_eq fun y ↦ if y.1 < k then (0 : ℝ≥0∞) else f y.1]
    exact tsum_congr fun i ↦ by simp [e, show ¬ (k + i < k) by omega]
  rw [← h1, ← h2, ← tsum_add]; exact tsum_congr fun n ↦ by split_ifs <;> simp

private theorem ofReal_sum_rpow_neg_rpow {a : ℕ → ℝ} (ha_pos : ∀ j, 0 < a j)
    {q α : ℝ} (hα_pos : 0 < α) {s : Finset ℕ} (hs : s.Nonempty) :
    (∑ j ∈ s, ENNReal.ofReal (a j) ^ (-q)) ^ α = ENNReal.ofReal ((∑ j ∈ s, a j ^ (-q)) ^ α) := by
  have hsum_pos : 0 < ∑ j ∈ s, a j ^ (-q) :=
    Finset.sum_pos (fun j _ ↦ Real.rpow_pos_of_pos (ha_pos j) _) hs
  rw [← ENNReal.ofReal_rpow_of_nonneg hsum_pos.le hα_pos.le,
    ENNReal.ofReal_sum_of_nonneg fun j _ ↦ Real.rpow_nonneg (ha_pos j).le _]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ ENNReal.ofReal_rpow_of_pos (ha_pos j)

private theorem sum_rpow_neg_pos {a : ℕ → ℝ} (ha : ∀ j, 0 < a j) {l : ℕ} (hl : 0 < l) (q : ℝ) :
    0 < ∑ j ∈ Finset.range l, a j ^ (-q) :=
  Finset.sum_pos (fun j _ ↦ Real.rpow_pos_of_pos (ha j) _) ⟨0, Finset.mem_range.mpr hl⟩

private theorem ofReal_div_enorm_rpow {z w : ℂ} {c a q : ℝ} (hz : z / w = ((c / a : ℝ) : ℂ))
    (hc : 0 ≤ c) (ha : 0 < a) (hq : 0 < q) :
    ‖z / w‖ₑ ^ q = ENNReal.ofReal (c ^ q * a ^ (-q)) := by
  have hnn : 0 ≤ c / a := div_nonneg hc ha.le
  rw [← ofReal_norm, hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn,
    ENNReal.ofReal_rpow_of_nonneg hnn hq.le, Real.div_rpow hc ha.le, div_eq_mul_inv,
    ← Real.rpow_neg ha.le]

private theorem bddAbove_comp_equiv {ι : Type*} (σ : ℕ ≃ ι) {f : ι → ℝ}
    (hf : BddAbove (Set.range f)) {g : ℕ → ℝ} (hfg : ∀ j, f (σ j) = g j) :
    BddAbove (Set.range g) := by
  simpa [Function.comp_def, hfg] using hf.mono (Set.range_comp_subset_range (fun j ↦ σ j) f)

private theorem card_filter_fin_lt {N m : ℕ} (hNm : m < N) :
    (Finset.univ.filter fun k : Fin N ↦ k.1 < m).card = m := by
  rw [← Fintype.card_subtype]
  exact (Fintype.card_congr ⟨fun k ↦ ⟨k.1.1, k.2⟩,
    fun k ↦ ⟨⟨k.1, lt_trans k.2 hNm⟩, k.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩).trans (Fintype.card_fin m)

private theorem rpow_increment_anti_step {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyx1 : y ≤ x + 1) :
    (y + 1) ^ α - y ^ α ≤ (x + 1) ^ α - x ^ α := by
  by_cases hxeq : x = y
  · subst hxeq; exact le_rfl
  have hlt : x < y := lt_of_le_of_ne hxy hxeq
  by_cases hαeq : α = 1
  · subst hαeq; simp
  have hα_lt : α < 1 := lt_of_le_of_ne hα1 hαeq
  have h1mα : 0 < 1 - α := sub_pos.mpr hα_lt
  have hbern : ∀ h : ℝ, -1 ≤ h → (1 + h) ^ α ≤ 1 + α * h := fun h hh ↦ by
    have hgm := Real.geom_mean_le_arith_mean2_weighted hα0.le h1mα.le (by linarith : 0 ≤ 1 + h)
      zero_le_one (add_sub_cancel α 1)
    simp only [Real.one_rpow, mul_one] at hgm; linarith
  have hx1 : 0 < x + 1 := by linarith
  have hy_pos : 0 < y := lt_of_le_of_lt hx hlt
  have h_upper : (y + 1) ^ α ≤ (x + 1) ^ α * (1 + α * ((y - x) / (x + 1))) := by
    have heq : y + 1 = (x + 1) * (1 + (y - x) / (x + 1)) := by field_simp; ring
    have hnn : 0 ≤ (y - x) / (x + 1) := div_nonneg (sub_nonneg.mpr hxy) hx1.le
    rw [heq, Real.mul_rpow hx1.le (by linarith)]
    exact mul_le_mul_of_nonneg_left (hbern _ (by linarith)) (Real.rpow_nonneg hx1.le _)
  have h_lower : x ^ α ≤ y ^ α * (1 + α * ((x - y) / y)) := by
    have heq : x = y * (1 + (x - y) / y) := by field_simp; ring
    have hge : -1 ≤ (x - y) / y := by rw [le_div_iff₀ hy_pos]; linarith
    conv_lhs => rw [heq, Real.mul_rpow hy_pos.le (by linarith)]
    exact mul_le_mul_of_nonneg_left (hbern _ hge) (Real.rpow_nonneg hy_pos.le _)
  have h_step1 : (x + 1) ^ α * ((y - x) / (x + 1)) ≤ y ^ α * ((y - x) / y) := by
    have h1 : (x + 1) ^ α * ((y - x) / (x + 1)) = (y - x) * (x + 1) ^ (α - 1) := by
      have : (x + 1) ^ α / (x + 1) = (x + 1) ^ (α - 1) := by rw [Real.rpow_sub hx1, Real.rpow_one]
      calc (x + 1) ^ α * ((y - x) / (x + 1)) = (y - x) * ((x + 1) ^ α / (x + 1)) := by ring
        _ = (y - x) * (x + 1) ^ (α - 1) := by rw [this]
    have h2 : y ^ α * ((y - x) / y) = (y - x) * y ^ (α - 1) := by
      have : y ^ α / y = y ^ (α - 1) := by rw [Real.rpow_sub hy_pos, Real.rpow_one]
      calc y ^ α * ((y - x) / y) = (y - x) * (y ^ α / y) := by ring
        _ = (y - x) * y ^ (α - 1) := by rw [this]
    rw [h1, h2]; exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hy_pos hyx1 (by linarith)) (sub_nonneg.mpr hxy)
  have h_u' : (y + 1) ^ α ≤ (x + 1) ^ α + α * ((x + 1) ^ α * ((y - x) / (x + 1))) := by linarith
  have h_l' : x ^ α ≤ y ^ α - α * (y ^ α * ((y - x) / y)) := by
    have : y ^ α * (1 + α * ((x - y) / y)) = y ^ α - α * (y ^ α * ((y - x) / y)) := by ring
    linarith
  nlinarith

private theorem rpow_increment_anti {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (y + 1) ^ α - y ^ α ≤ (x + 1) ^ α - x ^ α := by
  obtain ⟨k, hk⟩ := exists_nat_ge (y - x)
  let δ : ℝ := (y - x) / (k + 1 : ℕ)
  have hδ0 : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hxy) (by positivity)
  have hδ1 : δ ≤ 1 := by rw [div_le_one (by positivity)]; push_cast at hk ⊢; linarith
  have htel : ∀ n : ℕ,
      (x + (n : ℝ) * δ + 1) ^ α - (x + (n : ℝ) * δ) ^ α ≤ (x + 1) ^ α - x ^ α := by
    intro n; induction n with
    | zero => simp
    | succ n ih => exact (rpow_increment_anti_step hα0 hα1 (x := x + (n : ℝ) * δ)
        (y := x + ((n + 1 : ℕ) : ℝ) * δ) (by positivity)
        (by push_cast; nlinarith) (by push_cast; nlinarith)).trans ih
  have hy_eq : x + ((k + 1 : ℕ) : ℝ) * δ = y := by dsimp [δ]; field_simp; ring
  simpa only [hy_eq] using htel (k + 1)

private theorem sum_rpow_le_sum_increment_mul {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (N : ℕ) {z : ℕ → ℝ} (hz_anti : Antitone z) (hz_nonneg : ∀ r, 0 ≤ z r) :
    (∑ r ∈ Finset.range N, z r ^ (1 / α)) ^ α ≤
      ∑ r ∈ Finset.range N, ((r + 1 : ℝ) ^ α - (r : ℝ) ^ α) * z r := by
  induction N with
  | zero => simp [Real.zero_rpow hα0.ne']
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    set A := ∑ r ∈ Finset.range N, z r ^ (1 / α); set B := z N ^ (1 / α)
    have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hz_nonneg _) _
    have hB_nonneg : 0 ≤ B := Real.rpow_nonneg (hz_nonneg N) _
    have hNB : (N : ℝ) * B ≤ A := by
      calc (N : ℝ) * B = ∑ _r ∈ Finset.range N, B := by simp
        _ ≤ ∑ r ∈ Finset.range N, z r ^ (1 / α) := Finset.sum_le_sum fun r hr ↦
            Real.rpow_le_rpow (hz_nonneg N) (hz_anti (Finset.mem_range.mp hr).le) (by positivity)
    have hstep : (A + B) ^ α - A ^ α ≤ ((N + 1 : ℝ) ^ α - (N : ℝ) ^ α) * z N := by
      by_cases hB0 : B = 0
      · have hzN0 : z N = 0 := by
          by_contra hne
          exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (hz_nonneg N) (Ne.symm hne)) (1 / α)).ne' hB0
        simp [hB0, hzN0]
      have hB_pos : 0 < B := lt_of_le_of_ne hB_nonneg (Ne.symm hB0)
      have hBα : B ^ α = z N := by
        dsimp [B]; rw [← Real.rpow_mul (hz_nonneg N), one_div_mul_cancel hα0.ne', Real.rpow_one]
      have hinc := rpow_increment_anti hα0 hα1 (Nat.cast_nonneg N) ((le_div_iff₀ hB_pos).mpr hNB)
      have hscale : (A + B) ^ α - A ^ α = B ^ α * ((A / B + 1) ^ α - (A / B) ^ α) := by
        have hAB : A + B = B * (A / B + 1) := by field_simp
        have hA : A = B * (A / B) := (mul_div_cancel₀ A hB_pos.ne').symm
        rw [hAB, Real.mul_rpow hB_nonneg (by positivity), mul_sub]
        congr 1; rw [← Real.mul_rpow hB_nonneg (div_nonneg hA_nonneg hB_nonneg), ← hA]
      rw [hscale, hBα, mul_comm]; exact mul_le_mul_of_nonneg_right hinc (hz_nonneg N)
    linarith

private theorem abel_sum_by_parts (s w : ℕ → ℝ) (hs0 : s 0 = 0) (L : ℕ) :
    ∑ k ∈ Finset.range L, (s (k + 1) - s k) * w k =
      (∑ l ∈ Finset.range L, s (l + 1) * (w l - w (l + 1))) + s L * w L := by
  induction L with
  | zero => simp [hs0]
  | succ L ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring

private theorem sum_ordered_antitone_le_sum_distinct {a : ℕ → ℝ} (ha_anti : Antitone a)
    (ha_pos : ∀ j, 0 < a j) {q : ℝ} (hq_pos : 0 < q)
    {L : ℕ} {w : ℕ → ℝ} (hw_anti : Antitone w) (hw_nonneg : ∀ k, 0 ≤ w k) (g : Fin L ↪ ℕ) :
    ∑ k ∈ Finset.range L, a k ^ (-q) * w k ≤ ∑ k : Fin L, a (g k) ^ (-q) * w k.1 := by
  let b : Fin L → ℝ := fun k ↦ a (g k) ^ (-q); let σ := Tuple.sort b
  have hb_mono : Monotone (b ∘ σ) := Tuple.monotone_sort b
  have hle_b : ∀ k : Fin L, a k.1 ^ (-q) ≤ b (σ k) := by
    intro k
    have hcard :
        k.1 < ((Finset.univ.filter fun j : Fin L ↦ j ≤ k).image (fun j ↦ g (σ j))).card := by
      rw [Finset.card_image_of_injective _ fun a b hab ↦ σ.injective (g.injective hab)]
      have hsub : (Finset.range (k.1 + 1)).attach.image
          (fun j ↦ (⟨j.1, lt_of_lt_of_le (Finset.mem_range.mp j.2) k.2⟩ : Fin L)) ⊆
          Finset.univ.filter (fun j : Fin L ↦ j ≤ k) := by
        intro j hj; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp a.2)⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (Fin.mk.inj h)),
        Finset.card_attach, Finset.card_range] at hle; omega
    have hnotSub : ¬ ((Finset.univ.filter fun j : Fin L ↦ j ≤ k).image (fun j ↦ g (σ j)) ⊆
        Finset.range k.1) := fun hsub ↦ by
      have := Finset.card_le_card hsub; rw [Finset.card_range] at this; omega
    obtain ⟨n, hn_mem, hn_notRange⟩ := Finset.not_subset.mp hnotSub
    obtain ⟨j, hj_le, rfl⟩ := Finset.mem_image.mp hn_mem
    have hkn : k.1 ≤ g (σ j) := Nat.le_of_not_lt (by simpa using hn_notRange)
    calc a k.1 ^ (-q) ≤ a (g (σ j)) ^ (-q) :=
          Real.rpow_le_rpow_of_nonpos (ha_pos (g (σ j))) (ha_anti hkn) (by linarith)
      _ ≤ b (σ k) := hb_mono (Finset.mem_filter.mp hj_le).2
  have hantivary : Antivary (fun k : Fin L ↦ w k.1) (fun k : Fin L ↦ b (σ k)) :=
    fun i j hij ↦ hw_anti (le_of_not_ge fun hji ↦ not_le.mpr hij (hb_mono hji))
  rw [← Fin.sum_univ_eq_sum_range]
  calc ∑ k : Fin L, a k.1 ^ (-q) * w k.1
      ≤ ∑ k : Fin L, b (σ k) * w k.1 :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hle_b k) (hw_nonneg k.1)
    _ = ∑ k : Fin L, w k.1 * b (σ k) := Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    _ ≤ ∑ k : Fin L, w k.1 * b (σ (σ.symm k)) :=
        hantivary.sum_mul_le_sum_mul_comp_perm (σ := σ.symm)
    _ = ∑ k : Fin L, a (g k) ^ (-q) * w k.1 :=
        Finset.sum_congr rfl fun k _ ↦ by simp [b, mul_comm]

private theorem mem_weightedSeqBall_of_fin_prefix {ι : Type*} {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ∞)
    {Ψ : ι → ℂ} (hΨ_ne : ∀ i, Ψ i ≠ 0) (σ : ℕ ≃ ι) (l : ℕ)
    {c : ℝ} (hc_pos : 0 < c) (ha_pos : ∀ j, 0 < seqDecreasingRearrangement Ψ j)
    (hbal :
      c ^ q.toReal * (∑ j ∈ Finset.range l, seqDecreasingRearrangement Ψ j ^ (-q.toReal)) ≤ 1) :
    (fun i ↦ if σ.symm i < l then Ψ i * ((c / seqDecreasingRearrangement Ψ (σ.symm i) : ℝ) : ℂ)
      else 0) ∈ weightedSeqBall q Ψ := by
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  let a := seqDecreasingRearrangement Ψ
  let x₀ : ι → ℂ := fun i ↦ if σ.symm i < l then Ψ i * ((c / a (σ.symm i) : ℝ) : ℂ) else 0
  rw [mem_weightedSeqBall_iff]; refine ⟨fun i hΨi ↦ absurd hΨi (hΨ_ne i), ?_⟩
  rw [seqLpNorm_eq_tsum hq0 hq, ← σ.tsum_eq fun i ↦ ‖x₀ i / Ψ i‖ₑ ^ q.toReal]
  have hterm : ∀ j : ℕ, ‖x₀ (σ j) / Ψ (σ j)‖ₑ ^ q.toReal =
      if j < l then ENNReal.ofReal (c ^ q.toReal * a j ^ (-q.toReal)) else 0 := fun j ↦ by
    by_cases hjl : j < l
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hjl h]
      exact ofReal_div_enorm_rpow (by simp [x₀, hjl, mul_div_cancel_left₀ _ (hΨ_ne (σ j))])
        hc_pos.le (ha_pos j) hq_pos
    · simp [x₀, hjl, ENNReal.zero_rpow_of_pos hq_pos]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.range l) fun j hj ↦ by simp [Finset.mem_range.not.mp hj],
    Finset.sum_congr rfl fun j hj ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hj) h,
    ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (Real.rpow_nonneg hc_pos.le _)
      (Real.rpow_nonneg (ha_pos j).le _), ← Finset.mul_sum]
  exact (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hbal) (by positivity)).trans_eq
    (by rw [ENNReal.ofReal_one, ENNReal.one_rpow])

private theorem tendsto_norm_of_fin_prefix {ι : Type*} {Ψ : ι → ℂ}
    (hΨ_lim : Tendsto (fun i ↦ ‖Ψ i‖) cofinite (𝓝 0)) (σ : ℕ ≃ ι) (l : ℕ)
    {c : ℝ} (hc_pos : 0 < c) (ha_pos : ∀ j, 0 < seqDecreasingRearrangement Ψ j)
    (ha_anti : Antitone (seqDecreasingRearrangement Ψ)) :
    Tendsto (fun i ↦ ‖if σ.symm i < l then
      Ψ i * ((c / seqDecreasingRearrangement Ψ (σ.symm i) : ℝ) : ℂ) else 0‖) cofinite (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_mul] using hΨ_lim.mul_const (c / seqDecreasingRearrangement Ψ (l - 1)))
    (fun _ ↦ norm_nonneg _)
    (fun i ↦ by
      split_ifs with hlt
      · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg hc_pos.le (ha_pos _).le)]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hc_pos.le (ha_pos (l - 1)) (ha_anti (by omega)))
          (norm_nonneg _)
      · simp [mul_nonneg (norm_nonneg _) (div_nonneg hc_pos.le (ha_pos _).le)])

private theorem seqDecreasingRearrangement_fin_prefix {ι : Type*}
    {Ψ : ι → ℂ} (hΨ_lim : Tendsto (fun i ↦ ‖Ψ i‖) cofinite (𝓝 0))
    (σ : ℕ ≃ ι) (hσ : ∀ n, ‖Ψ (σ n)‖ = seqDecreasingRearrangement Ψ n)
    (l : ℕ) {c : ℝ} (hc_pos : 0 < c) (ha_pos : ∀ j, 0 < seqDecreasingRearrangement Ψ j)
    (ha_anti : Antitone (seqDecreasingRearrangement Ψ)) (k : ℕ) :
    seqDecreasingRearrangement (fun i ↦ if σ.symm i < l then
      Ψ i * ((c / seqDecreasingRearrangement Ψ (σ.symm i) : ℝ) : ℂ) else 0) k =
      if k < l then c else 0 := by
  let x₀ : ι → ℂ := fun i ↦ if σ.symm i < l then
    Ψ i * ((c / seqDecreasingRearrangement Ψ (σ.symm i) : ℝ) : ℂ) else 0
  have hx₀_lim := tendsto_norm_of_fin_prefix hΨ_lim σ l hc_pos ha_pos ha_anti
  rw [seqDecreasingRearrangement_def, ← decreasingRearrangement_comp_equiv σ
    (fun i ↦ ‖x₀ i‖) hx₀_lim.bddAbove_range_of_cofinite k]
  have hnorm_j : ∀ j, ‖x₀ (σ j)‖ = if j < l then c else 0 := fun j ↦ by
    dsimp [x₀]; simp only [Equiv.symm_apply_apply]; split_ifs with hjl
    · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hc_pos.le (ha_pos j).le), hσ j]
      exact mul_div_cancel₀ c (ha_pos j).ne'
    · simp
  have hbdd := bddAbove_comp_equiv σ hx₀_lim.bddAbove_range_of_cofinite hnorm_j
  simp_rw [hnorm_j]; split_ifs with hkl
  · refine le_antisymm
      (TauCeti.decreasingRearrangement_le_of_card_le hc_pos.le (s := ∅) (by simp)
        fun j _ ↦ by split_ifs <;> linarith)
      (TauCeti.le_decreasingRearrangement hbdd (n := k) (s := Finset.range (k + 1)) (by simp)
        fun j hj ↦ by rw [ite_eq_left_iff.mpr fun h ↦
          absurd (lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.succ_le_of_lt hkl)) h])
  · refine le_antisymm
      (TauCeti.decreasingRearrangement_le_of_card_le le_rfl (s := Finset.range l)
        (by simpa using Nat.le_of_not_lt hkl) fun j hj ↦ by
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_range.not.mp hj)])
      (TauCeti.decreasingRearrangement_nonneg k)

private theorem mem_weightedSeqBall_of_prefix_tail {ι : Type*} {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ∞)
    {Ψ : ι → ℂ} (hΨ_ne : ∀ i, Ψ i ≠ 0) (σ : ℕ ≃ ι) (l : ℕ)
    {c μ α r : ℝ} (hc_pos : 0 < c) (hμ_pos : 0 < μ)
    (ha_pos : ∀ j, 0 < seqDecreasingRearrangement Ψ j) (hα_exp : α * q.toReal = r)
    (hsum_R : Summable (fun j ↦ seqDecreasingRearrangement Ψ (l + j) ^ r))
    (hbal : c ^ q.toReal * (∑ j ∈ Finset.range l, seqDecreasingRearrangement Ψ j ^ (-q.toReal)) +
      μ ^ q.toReal * (∑' j, seqDecreasingRearrangement Ψ (l + j) ^ r) ≤ 1) :
    (fun i ↦ if σ.symm i < l then Ψ i * ((c / seqDecreasingRearrangement Ψ (σ.symm i) : ℝ) : ℂ)
      else Ψ i * ((μ * seqDecreasingRearrangement Ψ (σ.symm i) ^ α : ℝ) : ℂ)) ∈
      weightedSeqBall q Ψ := by
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq; let a := seqDecreasingRearrangement Ψ
  let x₀ : ι → ℂ := fun i ↦ if σ.symm i < l then Ψ i * ((c / a (σ.symm i) : ℝ) : ℂ)
    else Ψ i * ((μ * a (σ.symm i) ^ α : ℝ) : ℂ)
  rw [mem_weightedSeqBall_iff]; refine ⟨fun i hΨi ↦ absurd hΨi (hΨ_ne i), ?_⟩
  rw [seqLpNorm_eq_tsum hq0 hq, ← σ.tsum_eq (fun i ↦ ‖x₀ i / Ψ i‖ₑ ^ q.toReal),
    ← ennreal_sum_add_tsum_nat_add (fun j ↦ ‖x₀ (σ j) / Ψ (σ j)‖ₑ ^ q.toReal) l]
  have hhead_q : ∑ j ∈ Finset.range l, ‖x₀ (σ j) / Ψ (σ j)‖ₑ ^ q.toReal =
      ENNReal.ofReal (c ^ q.toReal * ∑ j ∈ Finset.range l, a j ^ (-q.toReal)) := by
    have hterm : ∀ j ∈ Finset.range l, ‖x₀ (σ j) / Ψ (σ j)‖ₑ ^ q.toReal =
        ENNReal.ofReal (c ^ q.toReal * a j ^ (-q.toReal)) := fun j hj ↦
      ofReal_div_enorm_rpow
        (by simp [x₀, Finset.mem_range.mp hj, mul_div_cancel_left₀ _ (hΨ_ne (σ j))])
        hc_pos.le (ha_pos j) hq_pos
    rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦
      mul_nonneg (Real.rpow_nonneg hc_pos.le _) (Real.rpow_nonneg (ha_pos j).le _),
      ← Finset.mul_sum]
  have htail_q : ∑' j, ‖x₀ (σ (l + j)) / Ψ (σ (l + j))‖ₑ ^ q.toReal =
      ENNReal.ofReal (μ ^ q.toReal * ∑' j, a (l + j) ^ r) := by
    have hterm : ∀ j, ‖x₀ (σ (l + j)) / Ψ (σ (l + j))‖ₑ ^ q.toReal =
        ENNReal.ofReal (μ ^ q.toReal * a (l + j) ^ r) := fun j ↦ by
      have hnot : ¬ (l + j < l) := by omega
      have hdiv : x₀ (σ (l + j)) / Ψ (σ (l + j)) = ((μ * a (l + j) ^ α : ℝ) : ℂ) := by
        simp [x₀, hnot, mul_div_cancel_left₀ _ (hΨ_ne (σ (l + j)))]
      have hnn : 0 ≤ μ * a (l + j) ^ α := mul_nonneg hμ_pos.le (Real.rpow_nonneg (ha_pos _).le _)
      rw [← ofReal_norm, hdiv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn,
        ENNReal.ofReal_rpow_of_nonneg hnn hq_pos.le,
        Real.mul_rpow hμ_pos.le (Real.rpow_nonneg (ha_pos _).le _),
        ← Real.rpow_mul (ha_pos _).le, hα_exp]
    simp_rw [hterm]; rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦
      mul_nonneg (Real.rpow_nonneg hμ_pos.le _) (Real.rpow_nonneg (ha_pos _).le _))
      (hsum_R.mul_left _), tsum_mul_left]
  rw [hhead_q, htail_q, ← ENNReal.ofReal_add
      (mul_nonneg (Real.rpow_nonneg hc_pos.le _)
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (ha_pos _).le _))
      (mul_nonneg (Real.rpow_nonneg hμ_pos.le _)
        (tsum_nonneg fun _ ↦ Real.rpow_nonneg (ha_pos _).le _))]
  exact (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hbal) (by positivity)).trans_eq
    (by rw [ENNReal.ofReal_one, ENNReal.one_rpow])

/-! ### 2. Best $m$-Term Sequence Approximation Theorems -/

/-- Best $m$-term approximation error of `weightedSeqBall q Ψ` when `0 < q ≤ p < ∞`
(Stepanets / Nguyen--Nguyen Theorem B). -/
theorem bestNTermSeqClassError_of_le {ι : Type*} [DecidableEq ι] [Infinite ι]
    {p q : ℝ≥0∞} (hq0 : q ≠ 0) (hqp : q ≤ p) (hp : p ≠ ∞) (m : ℕ)
    {Ψ : ι → ℂ} (hΨ_lim : Tendsto (fun i ↦ ‖Ψ i‖) cofinite (𝓝 0)) (hΨ_ne : ∀ i, Ψ i ≠ 0) :
    bestNTermSeqClassError p m (weightedSeqBall q Ψ) =
      ⨆ (l : {l : ℕ // m < l}),
        ENNReal.ofReal ((l.1 - m : ℝ) ^ (1 / p.toReal)) /
          (∑ j ∈ Finset.range l.1,
            ENNReal.ofReal (seqDecreasingRearrangement Ψ j) ^ (-q.toReal)) ^ (1 / q.toReal) := by
  have hq : q ≠ ∞ := ne_of_lt (lt_of_le_of_lt hqp (lt_top_iff_ne_top.mpr hp))
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hq0) hqp)
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hqp_real : q.toReal ≤ p.toReal := (ENNReal.toReal_le_toReal hq hp).mpr hqp
  obtain ⟨ha_pos, ha_anti, σ, hσ⟩ := weight_rearr_props hΨ_lim hΨ_ne
  let a : ℕ → ℝ := seqDecreasingRearrangement Ψ
  set RHS := ⨆ (l : {l : ℕ // m < l}),
    ENNReal.ofReal ((l.1 - m : ℝ) ^ (1 / p.toReal)) /
      (∑ j ∈ Finset.range l.1, ENNReal.ofReal (a j) ^ (-q.toReal)) ^ (1 / q.toReal)
  rw [bestNTermSeqClassError_def]
  apply le_antisymm
  · by_cases hRHS : RHS = ∞
    · simp [hRHS]
    set M := RHS.toReal ^ q.toReal
    have hM_nonneg : 0 ≤ M := Real.rpow_nonneg ENNReal.toReal_nonneg _
    have hM_bound : ∀ l : ℕ, m < l →
        (l - m : ℝ) ^ (q.toReal / p.toReal) ≤ M * ∑ j ∈ Finset.range l, a j ^ (-q.toReal) := by
      intro l hml
      have hterm_le : ENNReal.ofReal ((l - m : ℝ) ^ (1 / p.toReal)) /
          (∑ j ∈ Finset.range l, ENNReal.ofReal (a j) ^ (-q.toReal)) ^ (1 / q.toReal) ≤ RHS :=
        le_iSup (fun l' : {l' : ℕ // m < l'} ↦ ENNReal.ofReal ((l'.1 - m : ℝ) ^ (1 / p.toReal)) /
          (∑ j ∈ Finset.range l'.1, ENNReal.ofReal (a j) ^ (-q.toReal)) ^ (1 / q.toReal)) ⟨l, hml⟩
      have hsum_pos := sum_rpow_neg_pos ha_pos (by omega : 0 < l) q.toReal
      rw [ofReal_sum_rpow_neg_rpow ha_pos (by positivity) ⟨0, Finset.mem_range.mpr (by omega)⟩,
        ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hsum_pos _), ← ENNReal.ofReal_toReal hRHS,
        ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hterm_le
      have hmul := (div_le_iff₀ (Real.rpow_pos_of_pos hsum_pos _)).mp hterm_le
      have hlm_pos : (0 : ℝ) < l - m := sub_pos.mpr (Nat.cast_lt.mpr hml)
      calc (l - m : ℝ) ^ (q.toReal / p.toReal)
          = ((l - m : ℝ) ^ (1 / p.toReal)) ^ q.toReal := by
            rw [← Real.rpow_mul hlm_pos.le, one_div_mul_eq_div]
        _ ≤ (RHS.toReal * (∑ j ∈ Finset.range l, a j ^ (-q.toReal)) ^ (1 / q.toReal)) ^ q.toReal :=
            Real.rpow_le_rpow (Real.rpow_nonneg hlm_pos.le _) hmul hq_pos.le
        _ = M * ∑ j ∈ Finset.range l, a j ^ (-q.toReal) := by
            rw [Real.mul_rpow ENNReal.toReal_nonneg (Real.rpow_nonneg hsum_pos.le _),
              ← Real.rpow_mul hsum_pos.le, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
    refine iSup_le fun ⟨x, hx⟩ ↦ ?_
    have hx_lim := tendsto_norm_of_mem_weightedSeqBall hq0 hΨ_lim hΨ_ne hx
    rw [bestNTermSeqError_eq_tsum hp0 hp m hx_lim]
    let y : ℕ → ℝ := fun j ↦ ‖x (σ j)‖; let u : ℕ → ℝ := fun j ↦ ‖x (σ j) / Ψ (σ j)‖
    have hy_eq : ∀ j, y j = a j * u j := fun j ↦ by
      dsimp [y, u, a]; rw [← hσ j, ← norm_mul, mul_div_cancel₀ _ (hΨ_ne (σ j))]
    have hy_lim : Tendsto y cofinite (𝓝 0) := hx_lim.comp σ.injective.tendsto_cofinite
    have hy_rearr : ∀ k, seqDecreasingRearrangement x k = TauCeti.decreasingRearrangement y k :=
      fun k ↦ by
        rw [seqDecreasingRearrangement_def]
        exact (decreasingRearrangement_comp_equiv σ (fun i ↦ ‖x i‖)
          hx_lim.bddAbove_range_of_cofinite k).symm
    suffices h_tsum : ∑' j, ENNReal.ofReal (TauCeti.decreasingRearrangement y (m + j)) ^ p.toReal ≤
        ENNReal.ofReal (RHS.toReal ^ p.toReal) by
      simp_rw [hy_rearr]; exact (ENNReal.rpow_le_rpow h_tsum (by positivity)).trans_eq
        ((ofReal_rpow_one_div_cancel ENNReal.toReal_nonneg hp_pos).trans
          (ENNReal.ofReal_toReal hRHS))
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    obtain ⟨N, hN⟩ := s.bddAbove
    refine (Finset.sum_le_sum_of_subset
      fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hN hj))).trans ?_
    set L := m + (N + 1)
    let w : ℕ → ℝ := fun k ↦ TauCeti.decreasingRearrangement y k ^ q.toReal
    have hw_nonneg : ∀ k, 0 ≤ w k := fun k ↦
      Real.rpow_nonneg (TauCeti.decreasingRearrangement_nonneg k) _
    have hw_anti : Antitone w := fun i j hij ↦ Real.rpow_le_rpow
      (TauCeti.decreasingRearrangement_nonneg j)
      (TauCeti.antitone_decreasingRearrangement hij) hq_pos.le
    let step : ℕ → ℝ := fun k ↦ if k ≤ m then 0 else ((k - m : ℕ) : ℝ) ^ (q.toReal / p.toReal)
    have hstep_le : ∀ l : ℕ, step l ≤ M * ∑ j ∈ Finset.range l, a j ^ (-q.toReal) := fun l ↦ by
      dsimp [step]; split_ifs with hlm
      · exact mul_nonneg hM_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (ha_pos _).le _)
      · push Not at hlm; simpa only [Nat.cast_sub hlm.le] using hM_bound l hlm
    have hconc := sum_rpow_le_sum_increment_mul (div_pos hq_pos hp_pos)
      ((div_le_one hp_pos).mpr hqp_real) (N + 1)
      (z := fun r ↦ w (m + r)) (fun i j hij ↦ hw_anti (by omega)) (fun r ↦ hw_nonneg (m + r))
    have hconc_lhs :
        (∑ r ∈ Finset.range (N + 1), TauCeti.decreasingRearrangement y (m + r) ^ p.toReal) ^
          (q.toReal / p.toReal) ≤ ∑ k ∈ Finset.range L, (step (k + 1) - step k) * w k := by
      have hpow_eq : ∀ r, w (m + r) ^ (1 / (q.toReal / p.toReal)) =
          TauCeti.decreasingRearrangement y (m + r) ^ p.toReal := fun r ↦ by
        dsimp [w]; rw [← Real.rpow_mul (TauCeti.decreasingRearrangement_nonneg (m + r))]
        congr 1; field_simp
      simp_rw [hpow_eq] at hconc; refine hconc.trans_eq ?_
      dsimp [L]; rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right m (N + 1))]
      have hhead0 : ∑ k ∈ Finset.range m, (step (k + 1) - step k) * w k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have := Finset.mem_range.mp hk
          simp [step, show k + 1 ≤ m by omega, show k ≤ m by omega]
      rw [hhead0, zero_add, Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr (show Finset.range (m + (N + 1) - m) = Finset.range (N + 1) by
        congr 1; omega).symm fun r _ ↦ ?_
      congr 1; by_cases hr0 : r = 0
      · subst hr0; simp [step, Real.zero_rpow (div_pos hq_pos hp_pos).ne']
      · simp [step, show ¬ (m + r + 1 ≤ m) by omega, show ¬ (m + r ≤ m) by omega,
          show m + r + 1 - m = r + 1 by omega, show m + r - m = r by omega]
    have habel : ∑ k ∈ Finset.range L, (step (k + 1) - step k) * w k ≤
        M * ∑ k ∈ Finset.range L, a k ^ (-q.toReal) * w k := by
      rw [abel_sum_by_parts step w (by simp [step]) L]
      refine (add_le_add (Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right
          (hstep_le (l + 1)) (sub_nonneg.mpr (hw_anti (Nat.le_succ l))))
        (mul_le_mul_of_nonneg_right (hstep_le L) (hw_nonneg L))).trans_eq ?_
      have hrev := abel_sum_by_parts (fun l ↦ ∑ j ∈ Finset.range l, a j ^ (-q.toReal)) w
        (by simp) L
      have hrev' : ∑ k ∈ Finset.range L, a k ^ (-q.toReal) * w k =
          (∑ l ∈ Finset.range L, (∑ j ∈ Finset.range (l + 1), a j ^ (-q.toReal)) *
            (w l - w (l + 1))) + (∑ j ∈ Finset.range L, a j ^ (-q.toReal)) * w L := by
        simpa [Finset.sum_range_succ] using hrev
      rw [hrev', mul_add, Finset.mul_sum]
      exact congrArg₂ (· + ·)
        (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _)
        (by rw [← Finset.mul_sum]; exact mul_assoc _ _ _)
    have hw_sum_le1 : ∑ k ∈ Finset.range L, a k ^ (-q.toReal) * w k ≤ 1 := by
      let K_pos := (Finset.range L).filter fun k ↦ 0 < TauCeti.decreasingRearrangement y k
      by_cases hK : K_pos.card = 0
      · have hzero : ∀ k ∈ Finset.range L, w k = 0 := fun k hk ↦ by
          have hnot : ¬ (0 < TauCeti.decreasingRearrangement y k) := fun hpos ↦ by
            have hmem : k ∈ K_pos := Finset.mem_filter.mpr ⟨hk, hpos⟩
            have := Finset.card_pos.mpr ⟨k, hmem⟩; omega
          simp [w, le_antisymm (not_lt.mp hnot) (TauCeti.decreasingRearrangement_nonneg k),
            Real.zero_rpow hq_pos.ne']
        exact (Finset.sum_eq_zero fun k hk ↦ mul_eq_zero_of_right _ (hzero k hk)).trans_le
          zero_le_one
      have hK_range : K_pos = Finset.range K_pos.card := by
        have hdown : ∀ {i j}, i < j → j ∈ K_pos → i ∈ K_pos := fun {i j} hij hj ↦ by
          rw [Finset.mem_filter, Finset.mem_range] at hj ⊢
          exact ⟨by omega,
            lt_of_lt_of_le hj.2 (TauCeti.antitone_decreasingRearrangement hij.le)⟩
        by_contra hne
        obtain ⟨j, hj_mem, hj_ge⟩ := Finset.not_subset.mp fun hsub ↦
          hne (Finset.eq_of_subset_of_card_le hsub (by simp [Finset.card_range]))
        rw [Finset.mem_range, not_lt] at hj_ge
        have hsub : insert j (Finset.range K_pos.card) ⊆ K_pos := fun i hi ↦ by
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · exact hj_mem
          · exact hdown (lt_of_lt_of_le (Finset.mem_range.mp hi') hj_ge) hj_mem
        have := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hj_ge]), Finset.card_range] at this; omega
      set L' := K_pos.card
      have hL'_le : L' ≤ L :=
        (Finset.card_filter_le (Finset.range L) _).trans_eq (Finset.card_range L)
      have hsum_L' : ∑ k ∈ Finset.range L, a k ^ (-q.toReal) * w k =
          ∑ k ∈ Finset.range L', a k ^ (-q.toReal) * w k := by
        rw [← Finset.sum_range_add_sum_Ico _ hL'_le, add_eq_left]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hnot : k ∉ K_pos := by
          rw [hK_range, Finset.mem_range]; have := (Finset.mem_Ico.mp hk).1; omega
        have h0 : TauCeti.decreasingRearrangement y k = 0 := by
          by_contra hne
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2,
            lt_of_le_of_ne (TauCeti.decreasingRearrangement_nonneg k) (Ne.symm hne)⟩)
        simp [w, h0, Real.zero_rpow hq_pos.ne']
      rw [hsum_L']
      have hmem_L' : L' - 1 ∈ K_pos := hK_range.symm ▸ Finset.mem_range.mpr (by omega)
      obtain ⟨g, hg⟩ := exists_distinct_indices_rearrangement (fun _ ↦ norm_nonneg _) hy_lim
        (by omega) (Finset.mem_filter.mp hmem_L').2
      refine (sum_ordered_antitone_le_sum_distinct ha_anti ha_pos hq_pos
        hw_anti hw_nonneg g).trans ?_
      have hterm_u : ∀ k : Fin L', a (g k) ^ (-q.toReal) * w k.1 = u (g k) ^ q.toReal := fun k ↦ by
        dsimp [w]; rw [← hg k]
        change a (g k) ^ (-q.toReal) * y (g k) ^ q.toReal = u (g k) ^ q.toReal
        rw [hy_eq (g k)]; exact rpow_neg_mul_mul_rpow (ha_pos (g k)) (norm_nonneg _)
      rw [Finset.sum_congr rfl fun k _ ↦ hterm_u k]
      have hsum_img : ∑ k : Fin L', u (g k) ^ q.toReal =
          ∑ n ∈ Finset.univ.image g, u n ^ q.toReal :=
        (Finset.sum_image (s := Finset.univ) (f := fun n ↦ u n ^ q.toReal)
          (fun a _ b _ hab ↦ g.injective hab)).symm
      rw [hsum_img]; exact sum_norm_div_rpow_le_one hq0 hq hx σ (Finset.univ.image g)
    have hfin_real : ∑ r ∈ Finset.range (N + 1),
        TauCeti.decreasingRearrangement y (m + r) ^ p.toReal ≤ RHS.toReal ^ p.toReal := by
      have hsum_nn : 0 ≤ ∑ r ∈ Finset.range (N + 1),
          TauCeti.decreasingRearrangement y (m + r) ^ p.toReal := Finset.sum_nonneg fun _ _ ↦
        Real.rpow_nonneg (TauCeti.decreasingRearrangement_nonneg _) _
      calc ∑ r ∈ Finset.range (N + 1), TauCeti.decreasingRearrangement y (m + r) ^ p.toReal
          = ((∑ r ∈ Finset.range (N + 1), TauCeti.decreasingRearrangement y (m + r) ^ p.toReal) ^
              (q.toReal / p.toReal)) ^ (p.toReal / q.toReal) :=
            (rpow_div_rpow_cancel hsum_nn hq_pos.ne' hp_pos.ne').symm
        _ ≤ (RHS.toReal ^ q.toReal) ^ (p.toReal / q.toReal) := Real.rpow_le_rpow
            (Real.rpow_nonneg hsum_nn _)
            (hconc_lhs.trans (habel.trans (mul_le_of_le_one_right hM_nonneg hw_sum_le1)))
            (by positivity)
        _ = RHS.toReal ^ p.toReal := by
            rw [← Real.rpow_mul ENNReal.toReal_nonneg]; congr 1; field_simp
    simp_rw [ENNReal.ofReal_rpow_of_nonneg
      (TauCeti.decreasingRearrangement_nonneg _) hp_pos.le]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg
        (TauCeti.decreasingRearrangement_nonneg _) _,
      ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg ENNReal.toReal_nonneg _)]
    exact hfin_real
  · refine iSup_le fun ⟨l, hml⟩ ↦ ?_
    set A : ℝ := ∑ j ∈ Finset.range l, a j ^ (-q.toReal)
    have hA_pos := sum_rpow_neg_pos ha_pos (by omega : 0 < l) q.toReal
    let c : ℝ := A ^ (-(1 / q.toReal))
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hA_pos _
    have hc_bal : c ^ q.toReal * A ≤ 1 := by
      dsimp [c]; rw [← Real.rpow_mul hA_pos.le, neg_mul, one_div_mul_cancel hq_pos.ne',
        Real.rpow_neg_one, inv_mul_cancel₀ hA_pos.ne']
    let x₀ : ι → ℂ := fun i ↦ if σ.symm i < l then Ψ i * ((c / a (σ.symm i) : ℝ) : ℂ) else 0
    refine le_iSup_of_le (⟨x₀, mem_weightedSeqBall_of_fin_prefix hq0 hq hΨ_ne σ l
      hc_pos ha_pos hc_bal⟩ : weightedSeqBall q Ψ) ?_
    have hx₀_lim := tendsto_norm_of_fin_prefix hΨ_lim σ l hc_pos ha_pos ha_anti
    rw [bestNTermSeqError_eq_tsum hp0 hp m hx₀_lim]
    have hx₀_rearr : ∀ k, seqDecreasingRearrangement x₀ k = if k < l then c else 0 :=
      seqDecreasingRearrangement_fin_prefix hΨ_lim σ hσ l hc_pos ha_pos ha_anti
    have hsum_rhs : ∑' j, ENNReal.ofReal (seqDecreasingRearrangement x₀ (m + j)) ^ p.toReal =
        ENNReal.ofReal ((l - m : ℝ) * c ^ p.toReal) := by
      simp_rw [hx₀_rearr]; rw [tsum_eq_sum (s := Finset.range (l - m))]
      · have h1 : ∀ j ∈ Finset.range (l - m),
            ENNReal.ofReal (if m + j < l then c else 0) ^ p.toReal =
              ENNReal.ofReal (c ^ p.toReal) := fun j hj ↦ by
          simp [show m + j < l by have := Finset.mem_range.mp hj; omega,
            ENNReal.ofReal_rpow_of_nonneg hc_pos.le hp_pos.le]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, Nat.cast_sub hml.le,
          ENNReal.ofReal_mul (sub_nonneg.mpr (Nat.cast_le.mpr hml.le))]
      · intro j hj
        simp [show ¬ (m + j < l) by have := Finset.mem_range.not.mp hj; omega,
          ENNReal.zero_rpow_of_pos hp_pos]
    rw [hsum_rhs, ENNReal.ofReal_rpow_of_nonneg
        (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hml.le)) (Real.rpow_nonneg hc_pos.le _))
        (by positivity),
      ofReal_sum_rpow_neg_rpow ha_pos (by positivity) ⟨0, Finset.mem_range.mpr (by omega : 0 < l)⟩,
      ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hA_pos _)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hlm_pos : (0 : ℝ) < l - m := sub_pos.mpr (Nat.cast_lt.mpr hml)
    rw [Real.mul_rpow hlm_pos.le (Real.rpow_nonneg hc_pos.le _), ← Real.rpow_mul hc_pos.le,
      mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    dsimp [c]; rw [div_eq_mul_inv, ← Real.rpow_neg hA_pos.le]

/-- Existence and uniqueness of the balancing index $l_m > m$ in the regime $0 < p < q < \infty$. -/
theorem exists_balancingIndex {ι : Type*} [Infinite ι]
    {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ∞) (m : ℕ)
    {Ψ : ι → ℂ} (hΨ_lim : Tendsto (fun i ↦ ‖Ψ i‖) cofinite (𝓝 0)) (hΨ_ne : ∀ i, Ψ i ≠ 0) :
    ∃! l : ℕ, m < l ∧
      seqDecreasingRearrangement Ψ (l - 1) ^ (-q.toReal) ≤
        (1 / (l - m : ℝ)) *
          ∑ j ∈ Finset.range l, seqDecreasingRearrangement Ψ j ^ (-q.toReal) ∧
      (1 / (l - m : ℝ)) *
          ∑ j ∈ Finset.range l, seqDecreasingRearrangement Ψ j ^ (-q.toReal) <
        seqDecreasingRearrangement Ψ l ^ (-q.toReal) := by
  classical
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  obtain ⟨ha_pos, ha_anti, _, _⟩ := weight_rearr_props hΨ_lim hΨ_ne
  let a : ℕ → ℝ := seqDecreasingRearrangement Ψ
  have ha_lim : Tendsto a atTop (𝓝 0) := by
    change Tendsto (fun n ↦ seqDecreasingRearrangement Ψ n) atTop (𝓝 0)
    simp_rw [seqDecreasingRearrangement_def]; exact TauCeti.tendsto_decreasingRearrangement hΨ_lim
  have ha_mono : Monotone (fun j ↦ a j ^ (-q.toReal)) := fun i j hij ↦
    Real.rpow_le_rpow_of_nonpos (ha_pos j) (ha_anti hij) (neg_nonpos.mpr hq_pos.le)
  have hsub_pos : ∀ k : ℕ, m < k → (0 : ℝ) < (k : ℝ) - m := fun k hk ↦ by
    have : (m : ℝ) < k := Nat.cast_lt.mpr hk; linarith
  let S : ℕ → ℝ := fun l ↦ (1 / (l - m : ℝ)) * ∑ j ∈ Finset.range l, a j ^ (-q.toReal)
  have hS_rec : ∀ l, m < l →
      (((l + 1 : ℕ) : ℝ) - m) * S (l + 1) = ((l : ℝ) - m) * S l + a l ^ (-q.toReal) := by
    intro l hml; dsimp [S]; rw [Finset.sum_range_succ, mul_add]
    have hne1 : ((l + 1 : ℕ) : ℝ) - m ≠ 0 := (hsub_pos (l + 1) (by omega)).ne'
    have hne2 : (l : ℝ) - m ≠ 0 := (hsub_pos l hml).ne'; field_simp
  have hS_base : a m ^ (-q.toReal) ≤ S (m + 1) := by
    dsimp [S]; rw [show ((m + 1 : ℕ) : ℝ) - m = 1 by push_cast; ring, div_one, one_mul]
    exact Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (ha_pos j).le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self m))
  have hB_nonempty : ∃ l : ℕ, m < l ∧ S l < a l ^ (-q.toReal) := by
    have ht : Tendsto (fun l ↦ a l ^ (-q.toReal)) atTop atTop := by
      have hinv : Tendsto (fun l ↦ (a l)⁻¹) atTop atTop :=
        Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ha_lim (Eventually.of_forall ha_pos))
      refine ((tendsto_rpow_atTop hq_pos).comp hinv).congr fun l ↦ ?_
      dsimp [Function.comp_apply]; rw [Real.inv_rpow (ha_pos l).le, Real.rpow_neg (ha_pos l).le]
    obtain ⟨N, hN⟩ := (tendsto_atTop.mp ht (S (m + 1) + 1)).exists
    let l₁ := max (m + 1) N
    have hl₁_gt : S (m + 1) < a l₁ ^ (-q.toReal) := by
      have := ha_mono (le_max_right (m + 1) N); linarith
    by_contra! hall
    have hS_mono : ∀ k, m + 1 ≤ k → S k ≤ S (m + 1) := by
      intro k hk; induction k, hk using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk ih =>
        have hak : a k ^ (-q.toReal) ≤ S k := hall k (by omega)
        have hrec := hS_rec k (by omega); have hpos1 := hsub_pos (k + 1) (by omega)
        have hle : S (k + 1) ≤ S k := by
          rw [← mul_le_mul_iff_of_pos_left hpos1, hrec]; push_cast at hrec hpos1 ⊢; nlinarith
        exact hle.trans ih
    have hle1 := hall l₁ (by omega); have hle2 := hS_mono l₁ (le_max_left _ _); linarith
  let l₀ := Nat.find hB_nonempty; obtain ⟨hl₀_gt, hl₀_lt⟩ := Nat.find_spec hB_nonempty
  have hl₀_ge : a (l₀ - 1) ^ (-q.toReal) ≤ S l₀ := by
    by_cases heq : l₀ = m + 1
    · rw [heq]; simp [hS_base]
    · have hlt_prev : m < l₀ - 1 := by omega
      have hnot : ¬ (S (l₀ - 1) < a (l₀ - 1) ^ (-q.toReal)) := fun h ↦
        Nat.find_min hB_nonempty (by omega) ⟨hlt_prev, h⟩
      push Not at hnot
      have hrec := hS_rec (l₀ - 1) hlt_prev; rw [show l₀ - 1 + 1 = l₀ by omega] at hrec
      have hpos := hsub_pos l₀ hl₀_gt; have hpos_prev := hsub_pos (l₀ - 1) hlt_prev
      have hl₀_step : (l₀ : ℝ) = ((l₀ - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : l₀ = l₀ - 1 + 1)
      by_contra! hlt
      have hmul1 := (mul_lt_mul_iff_of_pos_left hpos).mpr hlt
      have hmul2 := mul_le_mul_of_nonneg_left hnot hpos_prev.le
      have hstep_eq : (↑(l₀ - 1) - ↑m) * a (l₀ - 1) ^ (-q.toReal) + a (l₀ - 1) ^ (-q.toReal) =
          (↑l₀ - ↑m) * a (l₀ - 1) ^ (-q.toReal) := by rw [hl₀_step]; ring
      rw [hrec] at hmul1; linarith
  refine ⟨l₀, ⟨hl₀_gt, hl₀_ge, hl₀_lt⟩, fun l' ⟨hl'_gt, hl'_ge, hl'_lt⟩ ↦ ?_⟩
  rcases lt_trichotomy l' l₀ with hlt | rfl | hgt
  · exact absurd ⟨hl'_gt, hl'_lt⟩ (Nat.find_min hB_nonempty hlt)
  · rfl
  · have htail : ∀ k, l₀ ≤ k → S (k + 1) < a k ^ (-q.toReal) := by
      intro k hk; induction k, hk using Nat.le_induction with
      | base =>
        have hrec := hS_rec l₀ hl₀_gt; have hpos1 := hsub_pos (l₀ + 1) (by omega)
        have : (m : ℝ) < l₀ := Nat.cast_lt.mpr hl₀_gt
        rw [← mul_lt_mul_iff_of_pos_left hpos1, hrec]; push_cast at hrec hpos1 ⊢; nlinarith
      | succ k hk ih =>
        have hrec := hS_rec (k + 1) (by omega); have hpos1 := hsub_pos (k + 1 + 1) (by omega)
        have hm_lt : (m : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
        have hk_le : a k ^ (-q.toReal) ≤ a (k + 1) ^ (-q.toReal) := ha_mono (Nat.le_succ k)
        rw [← mul_lt_mul_iff_of_pos_left hpos1, hrec]; push_cast at hrec hpos1 hm_lt ⊢; nlinarith
    have hcontra := htail (l' - 1) (by omega)
    rw [show l' - 1 + 1 = l' by omega] at hcontra; linarith

private theorem exists_finset_top_on_range (y : ℕ → ℝ) {l m : ℕ} (hml : m ≤ l) :
    ∃ γ : Finset ℕ, γ ⊆ Finset.range l ∧ γ.card = m ∧
      ∀ i ∈ γ, ∀ k ∈ Finset.range l \ γ, y k ≤ y i := by
  let σ := Tuple.sortDesc (fun j : Fin l ↦ y j.1)
  have hσ_anti : Antitone (fun j : Fin l ↦ y (σ j).1) :=
    fun i j hij ↦ Tuple.antitone_sortDesc (fun j : Fin l ↦ y j.1) hij
  let γ : Finset ℕ := (Finset.univ.filter fun j : Fin l ↦ j.1 < m).image (fun j ↦ (σ j).1)
  have hinj : Function.Injective (fun j : Fin l ↦ (σ j).1) := Fin.val_injective.comp σ.injective
  refine ⟨γ, fun i hi ↦ ?_, ?_, fun i hi k hk ↦ ?_⟩
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact Finset.mem_range.mpr (σ j).2
  · rw [Finset.card_image_of_injective _ hinj]
    by_cases heq : m = l
    · subst heq; simp
    · exact card_filter_fin_lt (lt_of_le_of_ne hml heq)
  · obtain ⟨ji, hji, rfl⟩ := Finset.mem_image.mp hi
    have hji_lt : ji.1 < m := (Finset.mem_filter.mp hji).2
    rw [Finset.mem_sdiff, Finset.mem_range] at hk
    let jk : Fin l := σ.symm ⟨k, hk.1⟩
    have hjk_ge : m ≤ jk.1 := by
      by_contra! hlt
      exact hk.2 (Finset.mem_image.mpr ⟨jk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
        by simp [jk]⟩)
    have hσjk : (σ jk).1 = k := by simp [jk]
    rw [← hσjk]; exact hσ_anti (Fin.le_iff_val_le_val.mpr (by omega))

private theorem two_term_holder {a₁ a₂ b₁ b₂ p q : ℝ} (hpq : p.HolderConjugate q)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    a₁ * b₁ + a₂ * b₂ ≤ (a₁ ^ p + a₂ ^ p) ^ (1 / p) * (b₁ ^ q + b₂ ^ q) ^ (1 / q) := by
  simpa [Fin.sum_univ_two] using Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
    (f := ![a₁, a₂]) (g := ![b₁, b₂]) hpq
    (fun i _ ↦ by fin_cases i <;> assumption) (fun i _ ↦ by fin_cases i <;> assumption)

/-- Exact balancing-index formula for the best $m$-term approximation error of
`weightedSeqBall q Ψ` in the regime `0 < p < q < ∞` (Stepanets / Nguyen--Nguyen Theorem B). -/
theorem bestNTermSeqClassError_of_lt {ι : Type*} [DecidableEq ι] [Infinite ι]
    {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hpq : p < q) (hq : q ≠ ∞) (m : ℕ)
    {Ψ : ι → ℂ} (hΨ_lim : Tendsto (fun i ↦ ‖Ψ i‖) cofinite (𝓝 0)) (hΨ_ne : ∀ i, Ψ i ≠ 0)
    (hsum : Summable (fun i ↦ ‖Ψ i‖ ^ (p.toReal * q.toReal / (q.toReal - p.toReal))))
    {l : ℕ} (hlm : m < l)
    (hbal_lo : seqDecreasingRearrangement Ψ (l - 1) ^ (-q.toReal) ≤
      (1 / (l - m : ℝ)) *
        ∑ j ∈ Finset.range l, seqDecreasingRearrangement Ψ j ^ (-q.toReal))
    (hbal_hi : (1 / (l - m : ℝ)) *
        ∑ j ∈ Finset.range l, seqDecreasingRearrangement Ψ j ^ (-q.toReal) <
      seqDecreasingRearrangement Ψ l ^ (-q.toReal)) :
    bestNTermSeqClassError p m (weightedSeqBall q Ψ) =
      (ENNReal.ofReal ((l - m : ℝ) ^ (q.toReal / (q.toReal - p.toReal))) /
        (∑ j ∈ Finset.range l,
          ENNReal.ofReal (seqDecreasingRearrangement Ψ j) ^ (-q.toReal)) ^
          (p.toReal / (q.toReal - p.toReal)) +
        ∑' j, ENNReal.ofReal (seqDecreasingRearrangement Ψ (l + j)) ^
          (p.toReal * q.toReal / (q.toReal - p.toReal))) ^
        ((q.toReal - p.toReal) / (p.toReal * q.toReal)) := by
  obtain ⟨hp, hq0, hp_pos, hq_pos, hpq_real⟩ := lt_exponent_props hp0 hpq hq
  have hqp_pos : 0 < q.toReal - p.toReal := sub_pos.mpr hpq_real
  set r := p.toReal * q.toReal / (q.toReal - p.toReal)
  have hr_pos : 0 < r := by positivity
  have hrp_eq : r / p.toReal = q.toReal / (q.toReal - p.toReal) := by dsimp [r]; field_simp
  have hrq_eq : r / q.toReal = p.toReal / (q.toReal - p.toReal) := by dsimp [r]; field_simp
  have hinv_r : 1 / r = (q.toReal - p.toReal) / (p.toReal * q.toReal) := by dsimp [r]; field_simp
  rw [bestNTermSeqClassError_def, ← hrp_eq, ← hrq_eq, ← hinv_r]
  obtain ⟨ha_pos, ha_anti, σ, hσ⟩ := weight_rearr_props hΨ_lim hΨ_ne
  let a : ℕ → ℝ := seqDecreasingRearrangement Ψ
  set A : ℝ := ∑ j ∈ Finset.range l, a j ^ (-q.toReal)
  have hA_pos := sum_rpow_neg_pos ha_pos (by omega : 0 < l) q.toReal
  have hsum_a : Summable (fun j ↦ a j ^ r) :=
    (σ.summable_iff.mpr hsum).congr fun j ↦ by dsimp [Function.comp]; rw [hσ j]
  set R : ℝ := ∑' j, a (l + j) ^ r
  have hsum_R : Summable (fun j ↦ a (l + j) ^ r) := hsum_a.comp_injective (add_right_injective l)
  have hR_pos : 0 < R := lt_of_lt_of_le (Real.rpow_pos_of_pos (ha_pos l) r)
    (hsum_R.le_tsum 0 fun _ _ ↦ Real.rpow_nonneg (ha_pos _).le _)
  have hlm_pos : (0 : ℝ) < l - m := sub_pos.mpr (Nat.cast_lt.mpr hlm)
  set D : ℝ := (l - m : ℝ) ^ (r / p.toReal) / A ^ (r / q.toReal) + R
  have hD_pos : 0 < D := by positivity
  have hRHS_eq : (ENNReal.ofReal ((l - m : ℝ) ^ (r / p.toReal)) /
      (∑ j ∈ Finset.range l, ENNReal.ofReal (a j) ^ (-q.toReal)) ^ (r / q.toReal) +
      ∑' j, ENNReal.ofReal (a (l + j)) ^ r) ^ (1 / r) = ENNReal.ofReal (D ^ (1 / r)) := by
    have hR_coe : ∑' j, ENNReal.ofReal (a (l + j)) ^ r = ENNReal.ofReal R := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (ha_pos _).le _) hsum_R]
      exact tsum_congr fun j ↦ ENNReal.ofReal_rpow_of_nonneg (ha_pos _).le hr_pos.le
    rw [ofReal_sum_rpow_neg_rpow ha_pos (by positivity) ⟨0, Finset.mem_range.mpr (by omega)⟩,
      hR_coe, ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hA_pos _),
      ← ENNReal.ofReal_add (by positivity) hR_pos.le,
      ENNReal.ofReal_rpow_of_nonneg hD_pos.le (by positivity)]
  rw [hRHS_eq]
  have hconj : Real.HolderConjugate (q.toReal / p.toReal) (r / p.toReal) := by
    rw [Real.holderConjugate_iff]; refine ⟨(one_lt_div hp_pos).mpr hpq_real, ?_⟩
    dsimp [r]; field_simp; ring
  apply le_antisymm
  · refine iSup_le fun ⟨x, hx⟩ ↦ ?_
    let u : ℕ → ℝ := fun j ↦ ‖x (σ j) / Ψ (σ j)‖; let y : ℕ → ℝ := fun j ↦ ‖x (σ j)‖
    have hy_eq : ∀ j, y j = a j * u j := fun j ↦ by
      dsimp [y, u, a]; rw [← hσ j, ← norm_mul, mul_div_cancel₀ _ (hΨ_ne (σ j))]
    have hu_sum := summable_norm_div_rpow hq0 hq hx σ
    have hu_le1 := tsum_norm_div_rpow_le_one hq0 hq hx σ
    rw [← hu_sum.sum_add_tsum_nat_add l] at hu_le1
    set U₁ := ∑ j ∈ Finset.range l, u j ^ q.toReal; set U₂ := ∑' j, u (l + j) ^ q.toReal
    have hU₁_U₂ : U₁ + U₂ ≤ 1 := by
      have hU₂_eq : ∑' i, u (i + l) ^ q.toReal = U₂ := tsum_congr fun i ↦ by rw [add_comm]
      rwa [hU₂_eq] at hu_le1
    have hU₁_nonneg : 0 ≤ U₁ := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hU₂_nonneg : 0 ≤ U₂ := tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    obtain ⟨γ₀, hγ₀_sub, hγ₀_card, hγ₀_top⟩ := exists_finset_top_on_range y hlm.le
    let γ : Finset ι := γ₀.image σ; rw [bestNTermSeqError_def]
    refine (iInf_le (fun γ' : {γ' : Finset ι // γ'.card ≤ m} ↦ coordSubspaceSeqError p γ'.1 x)
      ⟨γ, by rw [Finset.card_image_of_injective _ σ.injective, hγ₀_card]⟩).trans ?_
    rw [coordSubspaceSeqError_eq_coordProjSeqError hp0, coordProjSeqError_def,
      seqLpNorm_eq_tsum hp0 hp, ← σ.tsum_eq fun i ↦ ‖zeroOutFinset γ x i‖ₑ ^ p.toReal]
    let B₀ := Finset.range l \ γ₀
    have hB₀_card : B₀.card = l - m := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hγ₀_sub, Finset.card_range, hγ₀_card]
    have hq_avg : ∑ k ∈ B₀, y k ^ q.toReal ≤ (l - m : ℝ) * (U₁ / A) := by
      have hU₁_eq : U₁ = ∑ j ∈ Finset.range l, a j ^ (-q.toReal) * y j ^ q.toReal :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [hy_eq j]; exact (rpow_neg_mul_mul_rpow (ha_pos j) (norm_nonneg _)).symm
      have hw_le_avg : ∀ j ∈ Finset.range l, a j ^ (-q.toReal) ≤ A / (l - m : ℝ) := fun j hj ↦
        (Real.rpow_le_rpow_of_nonpos (ha_pos (l - 1))
          (ha_anti (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj))) (by linarith)).trans
          (by simpa only [one_div, inv_mul_eq_div] using hbal_lo)
      by_cases hm0 : m = 0
      · subst hm0
        have hγ₀_emp : γ₀ = ∅ := Finset.card_eq_zero.mp hγ₀_card
        have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hlm
        have hw_eq : ∀ j ∈ Finset.range l, a j ^ (-q.toReal) = A / (l : ℝ) := by
          have hsum0 : ∑ j ∈ Finset.range l, (A / (l : ℝ) - a j ^ (-q.toReal)) = 0 := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              mul_div_cancel₀ _ hl_pos.ne', sub_self]
          intro j hj
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
            sub_nonneg.mpr (by simpa using hw_le_avg i hi)).mp hsum0 j hj
          linarith
        have hU₁_val : U₁ = (A / (l : ℝ)) * ∑ j ∈ Finset.range l, y j ^ q.toReal := by
          rw [hU₁_eq, Finset.sum_congr rfl fun j hj ↦ by rw [hw_eq j hj], ← Finset.mul_sum]
        rw [show B₀ = Finset.range l by simp [B₀, hγ₀_emp], Nat.cast_zero, sub_zero, hU₁_val,
          mul_div_assoc', ← mul_assoc, mul_div_cancel₀ _ hl_pos.ne',
          mul_div_cancel_left₀ _ hA_pos.ne']
      · have hγ₀_ne : γ₀.Nonempty := Finset.card_pos.mp (by omega)
        set M := γ₀.inf' hγ₀_ne y
        have hM_nonneg : 0 ≤ M := (Finset.le_inf'_iff hγ₀_ne _).mpr fun _ _ ↦ norm_nonneg _
        have hγ₀_ge : ∀ i ∈ γ₀, M ≤ y i := fun i hi ↦ Finset.inf'_le _ hi
        have hB₀_le : ∀ k ∈ B₀, y k ≤ M := fun k hk ↦
          (Finset.le_inf'_iff hγ₀_ne _).mpr fun i hi ↦ hγ₀_top i hi k hk
        have hsplitA : (∑ i ∈ γ₀, a i ^ (-q.toReal)) + ∑ k ∈ B₀, a k ^ (-q.toReal) = A := by
          dsimp [B₀]; rw [Finset.sum_sdiff_eq_sub hγ₀_sub]; ring
        have hstep1 : (A / (l - m : ℝ)) * ∑ k ∈ B₀, y k ^ q.toReal ≤ U₁ := by
          have hB₀_card_r : (B₀.card : ℝ) = l - m := by rw [hB₀_card, Nat.cast_sub hlm.le]
          have hsum_diff : ∑ k ∈ B₀, a k ^ (-q.toReal) * (M ^ q.toReal - y k ^ q.toReal) ≤
              (A / (l - m : ℝ)) * ∑ k ∈ B₀, (M ^ q.toReal - y k ^ q.toReal) := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
              (hw_le_avg k (Finset.mem_sdiff.mp hk).1)
              (sub_nonneg.mpr (Real.rpow_le_rpow (norm_nonneg _) (hB₀_le k hk) hq_pos.le))
          have hid : (A / (l - m : ℝ)) * ∑ k ∈ B₀, y k ^ q.toReal =
              A * M ^ q.toReal - (A / (l - m : ℝ)) * ∑ k ∈ B₀, (M ^ q.toReal - y k ^ q.toReal) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hB₀_card_r]
            field_simp; ring
          have hγ_sum : (∑ i ∈ γ₀, a i ^ (-q.toReal)) * M ^ q.toReal ≤
              ∑ i ∈ γ₀, a i ^ (-q.toReal) * y i ^ q.toReal := by
            rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hM_nonneg (hγ₀_ge i hi) hq_pos.le)
              (Real.rpow_nonneg (ha_pos i).le _)
          have hB₀_expand : ∑ k ∈ B₀, a k ^ (-q.toReal) * (M ^ q.toReal - y k ^ q.toReal) =
              (∑ k ∈ B₀, a k ^ (-q.toReal)) * M ^ q.toReal -
                ∑ k ∈ B₀, a k ^ (-q.toReal) * y k ^ q.toReal := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
          have hU₁_split : ∑ j ∈ Finset.range l, a j ^ (-q.toReal) * y j ^ q.toReal =
              (∑ i ∈ γ₀, a i ^ (-q.toReal) * y i ^ q.toReal) +
                ∑ k ∈ B₀, a k ^ (-q.toReal) * y k ^ q.toReal := by
            dsimp [B₀]; rw [Finset.sum_sdiff_eq_sub hγ₀_sub]; ring
          have hsum_diff' : (∑ k ∈ B₀, a k ^ (-q.toReal)) * M ^ q.toReal -
              ∑ k ∈ B₀, a k ^ (-q.toReal) * y k ^ q.toReal ≤
              (A / (l - m : ℝ)) * ∑ k ∈ B₀, (M ^ q.toReal - y k ^ q.toReal) :=
            hB₀_expand ▸ hsum_diff
          have hAM : A * M ^ q.toReal = (∑ i ∈ γ₀, a i ^ (-q.toReal)) * M ^ q.toReal +
              (∑ k ∈ B₀, a k ^ (-q.toReal)) * M ^ q.toReal := by rw [← hsplitA, add_mul]
          rw [hid, hAM, hU₁_eq, hU₁_split]; linarith
        rw [← le_div_iff₀' (div_pos hA_pos hlm_pos)] at hstep1; refine hstep1.trans_eq ?_
        change U₁ / (A / (l - m : ℝ)) = (l - m : ℝ) * (U₁ / A)
        rw [div_div_eq_mul_div, mul_comm, mul_div_assoc]
    have hhead_p : ∑ k ∈ B₀, y k ^ p.toReal ≤
        ((l - m : ℝ) / A ^ (p.toReal / q.toReal)) * U₁ ^ (p.toReal / q.toReal) := by
      have hh := Real.inner_le_Lp_mul_Lq_of_nonneg (s := B₀) (f := fun k ↦ y k ^ p.toReal)
        (g := fun _ ↦ (1 : ℝ)) hconj (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (fun _ _ ↦ zero_le_one)
      simp only [mul_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul] at hh
      have hpow_q : ∀ k, (y k ^ p.toReal) ^ (q.toReal / p.toReal) = y k ^ q.toReal := fun k ↦ by
        rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp_pos.ne']
      simp_rw [hpow_q, show (B₀.card : ℝ) = l - m by rw [hB₀_card, Nat.cast_sub hlm.le]] at hh
      have h1 : (∑ k ∈ B₀, y k ^ q.toReal) ^ (1 / (q.toReal / p.toReal)) ≤
          ((l - m : ℝ) * (U₁ / A)) ^ (p.toReal / q.toReal) := by
        rw [one_div_div]; exact Real.rpow_le_rpow
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hq_avg (by positivity)
      refine hh.trans ((mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hlm_pos.le _)).trans_eq ?_)
      rw [one_div_div, Real.mul_rpow hlm_pos.le (div_nonneg hU₁_nonneg hA_pos.le),
        Real.div_rpow hU₁_nonneg hA_pos.le, mul_right_comm, ← Real.rpow_add hlm_pos]
      have hexp1 : p.toReal / q.toReal + p.toReal / r = 1 := by dsimp [r]; field_simp; ring
      rw [hexp1, Real.rpow_one]; ring
    have hsum_y_tail : Summable (fun j ↦ y (l + j) ^ p.toReal) := by
      have hdom : ∀ j, y (l + j) ^ p.toReal ≤ a (l + j) ^ r + u (l + j) ^ q.toReal := fun j ↦ by
        have hu_nn : 0 ≤ u (l + j) := norm_nonneg _
        rw [hy_eq (l + j), Real.mul_rpow (ha_pos _).le hu_nn]
        have hym := Real.geom_mean_le_arith_mean2_weighted (div_nonneg hp_pos.le hr_pos.le)
          (div_nonneg hp_pos.le hq_pos.le) (Real.rpow_nonneg (ha_pos (l + j)).le r)
          (Real.rpow_nonneg hu_nn q.toReal) (by dsimp [r]; field_simp; ring)
        rw [← Real.rpow_mul (ha_pos _).le, ← Real.rpow_mul hu_nn,
          mul_div_cancel₀ _ hr_pos.ne', mul_div_cancel₀ _ hq_pos.ne'] at hym
        have hle1 : p.toReal / r ≤ 1 := by
          rw [div_le_one hr_pos]; dsimp [r]; rw [le_div_iff₀ hqp_pos]
          nlinarith [sq_nonneg p.toReal]
        have hle2 : p.toReal / q.toReal ≤ 1 := (div_le_one hq_pos).mpr hpq_real.le
        exact hym.trans ((add_le_add (mul_le_of_le_one_left (Real.rpow_nonneg (ha_pos _).le _) hle1)
          (mul_le_of_le_one_left (Real.rpow_nonneg hu_nn _) hle2)).trans_eq (by ring))
      exact Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hdom
        (hsum_R.add (hu_sum.comp_injective (add_right_injective l)))
    have htail_p :
        ∑' j, y (l + j) ^ p.toReal ≤ R ^ (p.toReal / r) * U₂ ^ (p.toReal / q.toReal) := by
      have hh := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg hconj.symm
        (f := fun j ↦ a (l + j) ^ p.toReal) (g := fun j ↦ u (l + j) ^ p.toReal)
        (fun _ ↦ Real.rpow_nonneg (ha_pos _).le _) (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (by convert hsum_R using 1; ext j
            rw [← Real.rpow_mul (ha_pos _).le, mul_div_cancel₀ _ hp_pos.ne'])
        (by convert hu_sum.comp_injective (add_right_injective l) using 1; ext j
            dsimp [u]; rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp_pos.ne'])
      simp_rw [fun j ↦ show a (l + j) ^ p.toReal * u (l + j) ^ p.toReal = y (l + j) ^ p.toReal by
          rw [hy_eq (l + j), Real.mul_rpow (ha_pos _).le (norm_nonneg _)],
        fun j ↦ show (a (l + j) ^ p.toReal) ^ (r / p.toReal) = a (l + j) ^ r by
          rw [← Real.rpow_mul (ha_pos _).le, mul_div_cancel₀ _ hp_pos.ne'],
        fun j ↦ show (u (l + j) ^ p.toReal) ^ (q.toReal / p.toReal) = u (l + j) ^ q.toReal by
          rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp_pos.ne'], one_div_div] at hh
      exact hh
    have htotal_real :
        (∑ k ∈ B₀, y k ^ p.toReal) + ∑' j, y (l + j) ^ p.toReal ≤ D ^ (p.toReal / r) := by
      have h2 := two_term_holder hconj.symm
        (a₁ := (l - m : ℝ) / A ^ (p.toReal / q.toReal)) (a₂ := R ^ (p.toReal / r))
        (b₁ := U₁ ^ (p.toReal / q.toReal)) (b₂ := U₂ ^ (p.toReal / q.toReal))
        (by positivity) (by positivity) (by positivity) (by positivity)
      have ha1_pow : ((l - m : ℝ) / A ^ (p.toReal / q.toReal)) ^ (r / p.toReal) =
          (l - m : ℝ) ^ (r / p.toReal) / A ^ (r / q.toReal) := by
        rw [Real.div_rpow hlm_pos.le (Real.rpow_nonneg hA_pos.le _), ← Real.rpow_mul hA_pos.le]
        congr 2; dsimp [r]; field_simp
      rw [ha1_pow, rpow_div_rpow_cancel hR_pos.le hp_pos.ne' hr_pos.ne',
        rpow_div_rpow_cancel hU₁_nonneg hp_pos.ne' hq_pos.ne',
        rpow_div_rpow_cancel hU₂_nonneg hp_pos.ne' hq_pos.ne', one_div_div, one_div_div] at h2
      calc (∑ k ∈ B₀, y k ^ p.toReal) + ∑' j, y (l + j) ^ p.toReal
          ≤ ((l - m : ℝ) / A ^ (p.toReal / q.toReal)) * U₁ ^ (p.toReal / q.toReal) +
              R ^ (p.toReal / r) * U₂ ^ (p.toReal / q.toReal) := add_le_add hhead_p htail_p
        _ ≤ D ^ (p.toReal / r) * (U₁ + U₂) ^ (p.toReal / q.toReal) := h2
        _ ≤ D ^ (p.toReal / r) * 1 ^ (p.toReal / q.toReal) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (add_nonneg hU₁_nonneg hU₂_nonneg) hU₁_U₂ (by positivity))
            (Real.rpow_nonneg hD_pos.le _)
        _ = D ^ (p.toReal / r) := by simp
    have htsum_split : ∑' j, ‖zeroOutFinset γ x (σ j)‖ₑ ^ p.toReal =
        ENNReal.ofReal ((∑ k ∈ B₀, y k ^ p.toReal) + ∑' j, y (l + j) ^ p.toReal) := by
      rw [← ennreal_sum_add_tsum_nat_add (fun j ↦ ‖zeroOutFinset γ x (σ j)‖ₑ ^ p.toReal) l]
      have hhead_coe : ∑ j ∈ Finset.range l, ‖zeroOutFinset γ x (σ j)‖ₑ ^ p.toReal =
          ENNReal.ofReal (∑ k ∈ B₀, y k ^ p.toReal) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _,
          ← Finset.sum_sdiff hγ₀_sub]
        have hzero_γ₀ : ∑ j ∈ γ₀, ‖zeroOutFinset γ x (σ j)‖ₑ ^ p.toReal = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            rw [zeroOutFinset_of_mem (Finset.mem_image_of_mem σ hj), eNorm_zero,
              ENNReal.zero_rpow_of_pos hp_pos]
        rw [hzero_γ₀, add_zero]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hnot : σ k ∉ γ := by
          simp only [γ, Finset.mem_image, σ.injective.eq_iff]
          rintro ⟨j, hj, rfl⟩; exact (Finset.mem_sdiff.mp hk).2 hj
        rw [zeroOutFinset_of_notMem hnot, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
      have htail_coe : ∑' j, ‖zeroOutFinset γ x (σ (l + j))‖ₑ ^ p.toReal =
          ENNReal.ofReal (∑' j, y (l + j) ^ p.toReal) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsum_y_tail]
        refine tsum_congr fun j ↦ ?_
        have hnot : σ (l + j) ∉ γ := by
          simp only [γ, Finset.mem_image, σ.injective.eq_iff]
          rintro ⟨k, hk, hkl⟩; have := Finset.mem_range.mp (hγ₀_sub hk); omega
        rw [zeroOutFinset_of_notMem hnot, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
      rw [hhead_coe, htail_coe, ENNReal.ofReal_add
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    calc (∑' j, ‖zeroOutFinset γ x (σ j)‖ₑ ^ p.toReal) ^ (1 / p.toReal)
        = (ENNReal.ofReal ((∑ k ∈ B₀, y k ^ p.toReal) + ∑' j, y (l + j) ^ p.toReal)) ^
            (1 / p.toReal) := by rw [htsum_split]
      _ ≤ (ENNReal.ofReal (D ^ (p.toReal / r))) ^ (1 / p.toReal) :=
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal htotal_real) (by positivity)
      _ = ENNReal.ofReal (D ^ (1 / r)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hD_pos.le _) (by positivity),
            ← Real.rpow_mul hD_pos.le, show (p.toReal / r) * (1 / p.toReal) = 1 / r by field_simp]
  · set θ : ℝ := ((l - m : ℝ) ^ (r / p.toReal) / A ^ (r / q.toReal)) / D
    have hθ_pos : 0 < θ := by positivity
    let c : ℝ := (θ / A) ^ (1 / q.toReal); let μ : ℝ := D ^ (-(1 / q.toReal))
    have hc_pos : 0 < c := Real.rpow_pos_of_pos (div_pos hθ_pos hA_pos) _
    have hμ_pos : 0 < μ := Real.rpow_pos_of_pos hD_pos _
    have hcq : c ^ q.toReal = θ / A := by
      dsimp [c]; rw [← Real.rpow_mul (div_nonneg hθ_pos.le hA_pos.le),
        one_div_mul_cancel hq_pos.ne', Real.rpow_one]
    have hμq : μ ^ q.toReal = 1 / D := by
      dsimp [μ]; rw [← Real.rpow_mul hD_pos.le, neg_mul, one_div_mul_cancel hq_pos.ne',
        Real.rpow_neg_one, inv_eq_one_div]
    let α : ℝ := p.toReal / (q.toReal - p.toReal)
    have hα_exp : α * q.toReal = r := by dsimp [α, r]; ring
    have hbal_eq : c ^ q.toReal * A + μ ^ q.toReal * R ≤ 1 := by
      have hθD : θ * D + R = D := by dsimp [θ]; rw [div_mul_cancel₀ _ hD_pos.ne']
      rw [hcq, hμq, div_mul_cancel₀ _ hA_pos.ne', one_div_mul_eq_div,
        ← mul_div_cancel_right₀ θ hD_pos.ne', ← add_div, hθD, div_self hD_pos.ne']
    let x₀ : ι → ℂ := fun i ↦ if σ.symm i < l then Ψ i * ((c / a (σ.symm i) : ℝ) : ℂ)
      else Ψ i * ((μ * a (σ.symm i) ^ α : ℝ) : ℂ)
    refine le_iSup_of_le (⟨x₀, mem_weightedSeqBall_of_prefix_tail hq0 hq hΨ_ne σ l
      hc_pos hμ_pos ha_pos hα_exp hsum_R hbal_eq⟩ : weightedSeqBall q Ψ) ?_
    have hnorm_j : ∀ j, ‖x₀ (σ j)‖ = if j < l then c else μ * a j ^ (r / p.toReal) := fun j ↦ by
      dsimp [x₀]; simp only [Equiv.symm_apply_apply]; split_ifs with hjl
      · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, hσ j]
        change a j * |c / a j| = c; rw [abs_of_nonneg (div_nonneg hc_pos.le (ha_pos j).le)]
        exact mul_div_cancel₀ c (ha_pos j).ne'
      · rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg hμ_pos.le (Real.rpow_nonneg (ha_pos j).le _)), hσ j]
        change a j * (μ * a j ^ α) = μ * a j ^ (r / p.toReal)
        rw [mul_left_comm, ← Real.rpow_one_add' (ha_pos j).le (by dsimp [α]; positivity)]
        congr 2; dsimp [α, r]; field_simp; ring
    have hlt_c : μ * a l ^ (r / p.toReal) < c := by
      have hc_div_μ : (c / μ) ^ (q.toReal - p.toReal) = (l - m : ℝ) / A := by
        have hq_pow : (c / μ) ^ q.toReal =
            ((l - m : ℝ) ^ (r / p.toReal) / A ^ (r / q.toReal)) / A := by
          rw [Real.div_rpow hc_pos.le hμ_pos.le, hcq, hμq]; dsimp [θ]
          rw [div_div, mul_one_div, div_div_div_cancel_right₀ hD_pos.ne']
        calc (c / μ) ^ (q.toReal - p.toReal)
            = ((c / μ) ^ q.toReal) ^ ((q.toReal - p.toReal) / q.toReal) := by
              rw [← Real.rpow_mul (div_nonneg hc_pos.le hμ_pos.le)]; congr 1; field_simp
          _ = (((l - m : ℝ) ^ (r / p.toReal) / A ^ (r / q.toReal)) / A) ^
                ((q.toReal - p.toReal) / q.toReal) := by rw [hq_pow]
          _ = (l - m : ℝ) / A := by
              rw [Real.div_rpow (div_nonneg (Real.rpow_nonneg hlm_pos.le _)
                  (Real.rpow_nonneg hA_pos.le _)) hA_pos.le,
                Real.div_rpow (Real.rpow_nonneg hlm_pos.le _) (Real.rpow_nonneg hA_pos.le _),
                ← Real.rpow_mul hlm_pos.le, ← Real.rpow_mul hA_pos.le, div_div,
                ← Real.rpow_add hA_pos]
              congr 1
              · rw [show (r / p.toReal) * ((q.toReal - p.toReal) / q.toReal) = 1 by
                  dsimp [r]; field_simp, Real.rpow_one]
              · rw [show (r / q.toReal) * ((q.toReal - p.toReal) / q.toReal) +
                    (q.toReal - p.toReal) / q.toReal = 1 by dsimp [r]; field_simp; ring,
                  Real.rpow_one]
      have hal_lt :
          (a l ^ (r / p.toReal)) ^ (q.toReal - p.toReal) < (c / μ) ^ (q.toReal - p.toReal) := by
        rw [← Real.rpow_mul (ha_pos l).le, hrp_eq, div_mul_cancel₀ _ hqp_pos.ne',
          hc_div_μ, lt_div_iff₀' hA_pos]
        have hb : A < (l - m : ℝ) * a l ^ (-q.toReal) := by
          have := (mul_lt_mul_iff_of_pos_left hlm_pos).mpr hbal_hi
          rwa [one_div, mul_inv_cancel_left₀ hlm_pos.ne'] at this
        have hmul := mul_lt_mul_of_pos_right hb (Real.rpow_pos_of_pos (ha_pos l) q.toReal)
        rwa [mul_assoc, ← Real.rpow_add (ha_pos l), neg_add_cancel, Real.rpow_zero, mul_one] at hmul
      have hroot := Real.rpow_lt_rpow
        (Real.rpow_nonneg (Real.rpow_nonneg (ha_pos l).le _) _) hal_lt (one_div_pos.mpr hqp_pos)
      rw [← Real.rpow_mul (Real.rpow_nonneg (ha_pos l).le _),
        ← Real.rpow_mul (div_nonneg hc_pos.le hμ_pos.le),
        mul_one_div_cancel hqp_pos.ne', Real.rpow_one, Real.rpow_one] at hroot
      rw [mul_comm]; exact (lt_div_iff₀ hμ_pos).mp hroot
    have hx₀_lim : Tendsto (fun i ↦ ‖x₀ i‖) cofinite (𝓝 0) := by
      have ha_lim : Tendsto a atTop (𝓝 0) := by
        change Tendsto (fun n ↦ seqDecreasingRearrangement Ψ n) atTop (𝓝 0)
        simp_rw [seqDecreasingRearrangement_def]
        exact TauCeti.tendsto_decreasingRearrangement hΨ_lim
      have hcomp : Tendsto (fun j ↦ ‖x₀ (σ j)‖) cofinite (𝓝 0) := by
        rw [tendsto_order]
        refine ⟨fun b hb ↦ Eventually.of_forall fun j ↦ hb.trans_le (norm_nonneg _), fun ε hε ↦ ?_⟩
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
          ((tendsto_order.mp ha_lim).2 ((ε / μ) ^ (p.toReal / r)) (by positivity))
        rw [Filter.eventually_cofinite]
        refine (Finset.finite_toSet (Finset.range (max l N))).subset fun j hj ↦ ?_
        by_contra hlt; rw [Finset.mem_coe, Finset.mem_range] at hlt
        have hnotl : ¬ (j < l) := not_lt.mpr ((le_max_left l N).trans (not_lt.mp hlt))
        have hlt_a := hN j ((le_max_right l N).trans (not_lt.mp hlt))
        have hpow_lt : μ * a j ^ (r / p.toReal) < ε := by
          have h1 := mul_lt_mul_of_pos_left
            (Real.rpow_lt_rpow (ha_pos j).le hlt_a (by positivity : 0 < r / p.toReal)) hμ_pos
          rwa [← Real.rpow_mul (div_nonneg hε.le hμ_pos.le),
            div_mul_div_cancel₀ hr_pos.ne', div_self hp_pos.ne', Real.rpow_one,
            mul_div_cancel₀ _ hμ_pos.ne'] at h1
        have hj' : ε ≤ ‖x₀ (σ j)‖ := not_lt.mp hj
        rw [hnorm_j j, ite_eq_right_iff.mpr fun h ↦ absurd h hnotl] at hj'; linarith
      exact (hcomp.comp σ.symm.injective.tendsto_cofinite).congr fun i ↦ by simp
    rw [bestNTermSeqError_eq_tsum hp0 hp m hx₀_lim]
    have hx₀_rearr : ∀ k, seqDecreasingRearrangement x₀ k =
        if k < l then c else μ * a k ^ (r / p.toReal) := fun k ↦ by
      rw [seqDecreasingRearrangement_def, ← decreasingRearrangement_comp_equiv σ
        (fun i ↦ ‖x₀ i‖) hx₀_lim.bddAbove_range_of_cofinite k]
      have hbdd := bddAbove_comp_equiv σ hx₀_lim.bddAbove_range_of_cofinite hnorm_j
      simp_rw [hnorm_j]
      have hf_anti : Antitone (fun j ↦ if j < l then c else μ * a j ^ (r / p.toReal)) := by
        intro i j hij; dsimp only
        by_cases hjl : j < l <;> by_cases hil : i < l
        · simp [hjl, hil]
        · omega
        · simp only [hjl, hil, ↓reduceIte]
          exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (ha_pos j).le (ha_anti (by omega))
            (div_nonneg hr_pos.le hp_pos.le)) hμ_pos.le).trans hlt_c.le
        · simp only [hjl, hil, ↓reduceIte]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (ha_pos j).le (ha_anti hij)
            (div_nonneg hr_pos.le hp_pos.le)) hμ_pos.le
      refine le_antisymm
        (TauCeti.decreasingRearrangement_le_of_card_le
          (by split_ifs
              · exact hc_pos.le
              · exact mul_nonneg hμ_pos.le (Real.rpow_nonneg (ha_pos k).le _))
          (s := Finset.range k) (by simp) fun j hj ↦
            hf_anti (Nat.le_of_not_lt (Finset.mem_range.not.mp hj)))
        (TauCeti.le_decreasingRearrangement hbdd (n := k) (s := Finset.range (k + 1)) (by simp)
          fun j hj ↦ hf_anti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    rw [tsum_congr (fun j ↦ by rw [hx₀_rearr (m + j)]), ← ennreal_sum_add_tsum_nat_add
      (fun j ↦ ENNReal.ofReal (if m + j < l then c else μ * a (m + j) ^ (r / p.toReal)) ^ p.toReal)
      (l - m)]
    have hhead_p' : ∑ j ∈ Finset.range (l - m),
        ENNReal.ofReal (if m + j < l then c else μ * a (m + j) ^ (r / p.toReal)) ^ p.toReal =
        ENNReal.ofReal ((l - m : ℝ) * c ^ p.toReal) := by
      have hterm : ∀ j ∈ Finset.range (l - m),
          ENNReal.ofReal (if m + j < l then c else μ * a (m + j) ^ (r / p.toReal)) ^ p.toReal =
            ENNReal.ofReal (c ^ p.toReal) := fun j hj ↦ by
        simp [show m + j < l by have := Finset.mem_range.mp hj; omega,
          ENNReal.ofReal_rpow_of_nonneg hc_pos.le hp_pos.le]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, Nat.cast_sub hlm.le,
        ENNReal.ofReal_mul (sub_nonneg.mpr (Nat.cast_le.mpr hlm.le))]
    have htail_p' : ∑' j, ENNReal.ofReal (if m + (l - m + j) < l then c else
          μ * a (m + (l - m + j)) ^ (r / p.toReal)) ^ p.toReal =
        ENNReal.ofReal (R * μ ^ p.toReal) := by
      have hterm : ∀ j, ENNReal.ofReal (if m + (l - m + j) < l then c else
            μ * a (m + (l - m + j)) ^ (r / p.toReal)) ^ p.toReal =
          ENNReal.ofReal (μ ^ p.toReal * a (l + j) ^ r) := fun j ↦ by
        have hidx : m + (l - m + j) = l + j := by omega
        have hnot : ¬ (l + j < l) := by omega
        rw [hidx, ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
          ENNReal.ofReal_rpow_of_nonneg
            (mul_nonneg hμ_pos.le (Real.rpow_nonneg (ha_pos (l + j)).le _)) hp_pos.le,
          Real.mul_rpow hμ_pos.le (Real.rpow_nonneg (ha_pos _).le _),
          ← Real.rpow_mul (ha_pos _).le, div_mul_cancel₀ _ hp_pos.ne']
      simp_rw [hterm]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg (Real.rpow_nonneg hμ_pos.le _)
          (Real.rpow_nonneg (ha_pos _).le _)) (hsum_R.mul_left _), tsum_mul_left, mul_comm R]
    rw [hhead_p', htail_p',
      ← ENNReal.ofReal_add (mul_nonneg hlm_pos.le (Real.rpow_nonneg hc_pos.le _))
        (mul_nonneg hR_pos.le (Real.rpow_nonneg hμ_pos.le _)),
      ENNReal.ofReal_rpow_of_nonneg
        (add_nonneg (mul_nonneg hlm_pos.le (Real.rpow_nonneg hc_pos.le _))
          (mul_nonneg hR_pos.le (Real.rpow_nonneg hμ_pos.le _))) (by positivity)]
    have hsum_val : (l - m : ℝ) * c ^ p.toReal + R * μ ^ p.toReal = D ^ (p.toReal / r) := by
      have hcp : c ^ p.toReal = (θ / A) ^ (p.toReal / q.toReal) := by
        rw [← hcq, ← Real.rpow_mul hc_pos.le]; congr 1; field_simp
      have hμp : μ ^ p.toReal = D ^ (-(p.toReal / q.toReal)) := by
        dsimp [μ]; rw [← Real.rpow_mul hD_pos.le]; congr 1; ring
      have hterm1 : (l - m : ℝ) * c ^ p.toReal = (D - R) * D ^ (-(p.toReal / q.toReal)) := by
        rw [hcp, Real.div_rpow hθ_pos.le hA_pos.le]; dsimp [θ]
        rw [Real.div_rpow (div_nonneg (Real.rpow_nonneg hlm_pos.le _)
          (Real.rpow_nonneg hA_pos.le _)) hD_pos.le,
          Real.div_rpow (Real.rpow_nonneg hlm_pos.le _) (Real.rpow_nonneg hA_pos.le _),
          ← Real.rpow_mul hlm_pos.le, ← Real.rpow_mul hA_pos.le]
        have h1 : (r / p.toReal) * (p.toReal / q.toReal) = p.toReal / (q.toReal - p.toReal) := by
          dsimp [r]; field_simp
        have h2 : (r / q.toReal) * (p.toReal / q.toReal) + p.toReal / q.toReal = r / q.toReal := by
          dsimp [r]; field_simp; ring
        have hDR : D - R = (l - m : ℝ) ^ (r / p.toReal) / A ^ (r / q.toReal) := by dsimp [D]; ring
        have hA_pow : A ^ (r / q.toReal * (p.toReal / q.toReal)) * A ^ (p.toReal / q.toReal) =
            A ^ (r / q.toReal) := by rw [← Real.rpow_add hA_pos, h2]
        rw [h1]; change (l - m : ℝ) * ((l - m : ℝ) ^ (p.toReal / (q.toReal - p.toReal)) /
          A ^ (r / q.toReal * (p.toReal / q.toReal)) /
          D ^ (p.toReal / q.toReal) / A ^ (p.toReal / q.toReal)) = _
        calc (l - m : ℝ) * ((l - m : ℝ) ^ (p.toReal / (q.toReal - p.toReal)) /
              A ^ (r / q.toReal * (p.toReal / q.toReal)) /
              D ^ (p.toReal / q.toReal) / A ^ (p.toReal / q.toReal))
            = ((l - m : ℝ) * (l - m : ℝ) ^ (p.toReal / (q.toReal - p.toReal))) /
                (A ^ (r / q.toReal * (p.toReal / q.toReal)) * A ^ (p.toReal / q.toReal)) /
                D ^ (p.toReal / q.toReal) := by ring
          _ = (l - m : ℝ) ^ (r / p.toReal) / A ^ (r / q.toReal) * D ^ (-(p.toReal / q.toReal)) := by
              rw [hA_pow, ← Real.rpow_one_add' hlm_pos.le (by positivity),
                show 1 + p.toReal / (q.toReal - p.toReal) = r / p.toReal by
                  dsimp [r]; field_simp; ring, div_eq_mul_inv, ← Real.rpow_neg hD_pos.le]
          _ = (D - R) * D ^ (-(p.toReal / q.toReal)) := by rw [hDR]
      have h1m : 1 + -(p.toReal / q.toReal) ≠ 0 := by
        have : p.toReal / q.toReal < 1 := (div_lt_one hq_pos).mpr hpq_real; linarith
      rw [hterm1, hμp, ← add_mul, sub_add_cancel, ← Real.rpow_one_add' hD_pos.le h1m]
      congr 1; dsimp [r]; field_simp; ring
    rw [hsum_val, ← Real.rpow_mul hD_pos.le,
      show (p.toReal / r) * (1 / p.toReal) = 1 / r by field_simp]

/-- Zero-term (`m = 0`) specialization of the best $m$-term approximation error of
`weightedSeqBall q Ψ` when `0 < p < q < ∞`. -/
theorem bestNTermSeqClassError_zero_of_lt {ι : Type*} [DecidableEq ι] [Infinite ι]
    {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hpq : p < q) (hq : q ≠ ∞)
    {Ψ : ι → ℂ} (hΨ_lim : Tendsto (fun i ↦ ‖Ψ i‖) cofinite (𝓝 0)) (hΨ_ne : ∀ i, Ψ i ≠ 0)
    (hsum : Summable (fun i ↦ ‖Ψ i‖ ^ (p.toReal * q.toReal / (q.toReal - p.toReal)))) :
    bestNTermSeqClassError p 0 (weightedSeqBall q Ψ) =
      (∑' j, ENNReal.ofReal (seqDecreasingRearrangement Ψ j) ^
        (p.toReal * q.toReal / (q.toReal - p.toReal))) ^
        ((q.toReal - p.toReal) / (p.toReal * q.toReal)) := by
  obtain ⟨_, hq0, _, hq_pos, hpq_real⟩ := lt_exponent_props hp0 hpq hq
  set r := p.toReal * q.toReal / (q.toReal - p.toReal); have hr_pos : 0 < r := by positivity
  obtain ⟨l, ⟨hl0, hbal_lo, hbal_hi⟩, _⟩ := exists_balancingIndex hq0 hq 0 hΨ_lim hΨ_ne
  rw [bestNTermSeqClassError_of_lt hp0 hpq hq 0 hΨ_lim hΨ_ne hsum hl0 hbal_lo hbal_hi]; congr 1
  obtain ⟨ha_pos, ha_anti, _, _⟩ := weight_rearr_props hΨ_lim hΨ_ne
  let a : ℕ → ℝ := seqDecreasingRearrangement Ψ
  have hterm_nn : ∀ i ∈ Finset.range l, 0 ≤ a (l - 1) ^ (-q.toReal) - a i ^ (-q.toReal) :=
    fun i hi ↦ sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (ha_pos (l - 1))
      (ha_anti (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))) (by linarith))
  have hconst : ∀ j ∈ Finset.range l, a j = a 0 := by
    have hsum0 : ∑ j ∈ Finset.range l, (a (l - 1) ^ (-q.toReal) - a j ^ (-q.toReal)) = 0 := by
      have hle : (l : ℝ) * a (l - 1) ^ (-q.toReal) ≤ ∑ j ∈ Finset.range l, a j ^ (-q.toReal) := by
        change a (l - 1) ^ (-q.toReal) ≤
          (1 / (l - (0 : ℕ) : ℝ)) * ∑ j ∈ Finset.range l, a j ^ (-q.toReal) at hbal_lo
        rw [Nat.cast_zero, sub_zero, one_div, inv_mul_eq_div] at hbal_lo
        have hmul := (le_div_iff₀ (Nat.cast_pos.mpr hl0)).mp hbal_lo
        rw [mul_comm] at hmul; exact hmul
      have hge : ∑ j ∈ Finset.range l, a j ^ (-q.toReal) ≤ (l : ℝ) * a (l - 1) ^ (-q.toReal) := by
        calc ∑ j ∈ Finset.range l, a j ^ (-q.toReal)
            ≤ ∑ _j ∈ Finset.range l, a (l - 1) ^ (-q.toReal) := Finset.sum_le_sum fun j hj ↦
              Real.rpow_le_rpow_of_nonpos (ha_pos (l - 1))
                (ha_anti (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj))) (by linarith)
          _ = (l : ℝ) * a (l - 1) ^ (-q.toReal) := by simp
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; linarith
    intro j hj
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0 j hj
    have h0' := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0 0 (Finset.mem_range.mpr hl0)
    have heq_pow : a j ^ (-q.toReal) = a 0 ^ (-q.toReal) := by linarith
    have hinv := congr_arg (fun t : ℝ ↦ t ^ (-(1 / q.toReal))) heq_pow
    rw [← Real.rpow_mul (ha_pos j).le, ← Real.rpow_mul (ha_pos 0).le] at hinv
    have hexp : (-q.toReal) * (-(1 / q.toReal)) = 1 := by field_simp
    simp only [hexp, Real.rpow_one] at hinv; exact hinv
  have hsum_const : ∀ e : ℝ, ∑ j ∈ Finset.range l, ENNReal.ofReal (a j) ^ e =
      ENNReal.ofReal ((l : ℝ) * a 0 ^ e) := fun e ↦ by
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [hconst j hj, ENNReal.ofReal_rpow_of_pos (ha_pos 0)],
      Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg l)]
  have hhead_eq : ENNReal.ofReal ((l - (0 : ℕ) : ℝ) ^ (q.toReal / (q.toReal - p.toReal))) /
      (∑ j ∈ Finset.range l, ENNReal.ofReal (a j) ^ (-q.toReal)) ^
        (p.toReal / (q.toReal - p.toReal)) =
      ∑ j ∈ Finset.range l, ENNReal.ofReal (a j) ^ r := by
    rw [hsum_const (-q.toReal), hsum_const r, Nat.cast_zero, sub_zero,
      ENNReal.ofReal_rpow_of_nonneg
        (mul_nonneg (Nat.cast_nonneg l) (Real.rpow_nonneg (ha_pos 0).le _)) (by positivity),
      ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos (mul_pos (Nat.cast_pos.mpr hl0)
        (Real.rpow_pos_of_pos (ha_pos 0) _)) _)]
    congr 1
    rw [Real.mul_rpow (Nat.cast_nonneg l) (Real.rpow_nonneg (ha_pos 0).le _),
      ← Real.rpow_mul (ha_pos 0).le, div_eq_mul_inv, mul_inv,
      ← mul_assoc, ← Real.rpow_neg (Nat.cast_pos.mpr hl0).le,
      ← Real.rpow_add (Nat.cast_pos.mpr hl0), ← Real.rpow_neg (ha_pos 0).le]
    have hexp_l : q.toReal / (q.toReal - p.toReal) + -(p.toReal / (q.toReal - p.toReal)) = 1 := by
      field_simp; ring
    have hexp_a : -(-q.toReal * (p.toReal / (q.toReal - p.toReal))) = r := by dsimp [r]; field_simp
    rw [hexp_l, Real.rpow_one, hexp_a]
  rw [hhead_eq, ennreal_sum_add_tsum_nat_add
    (fun j ↦ ENNReal.ofReal (seqDecreasingRearrangement Ψ j) ^ r) l]

/-- Best $m$-term approximation error of `weightedSeqBall q Ψ` when `0 < q < p = ∞`. -/
theorem bestNTermSeqClassError_top_of_lt {ι : Type*} [DecidableEq ι] [Infinite ι]
    {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ∞) (m : ℕ)
    {Ψ : ι → ℂ} (hΨ_lim : Tendsto (fun i ↦ ‖Ψ i‖) cofinite (𝓝 0)) (hΨ_ne : ∀ i, Ψ i ≠ 0) :
    bestNTermSeqClassError ∞ m (weightedSeqBall q Ψ) =
      1 / (∑ j ∈ Finset.range (m + 1),
        ENNReal.ofReal (seqDecreasingRearrangement Ψ j) ^ (-q.toReal)) ^ (1 / q.toReal) := by
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  obtain ⟨ha_pos, ha_anti, σ, hσ⟩ := weight_rearr_props hΨ_lim hΨ_ne
  let a : ℕ → ℝ := seqDecreasingRearrangement Ψ
  set A : ℝ := ∑ j ∈ Finset.range (m + 1), a j ^ (-q.toReal)
  have hA_pos := sum_rpow_neg_pos ha_pos (by omega : 0 < m + 1) q.toReal
  rw [bestNTermSeqClassError_def,
    ofReal_sum_rpow_neg_rpow ha_pos (by positivity) ⟨0, Finset.mem_range.mpr (by omega)⟩,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hA_pos _)]
  apply le_antisymm
  · refine iSup_le fun ⟨x, hx⟩ ↦ ?_
    have hx_lim := tendsto_norm_of_mem_weightedSeqBall hq0 hΨ_lim hΨ_ne hx
    rw [bestNTermSeqError_top m hx_lim]; refine ENNReal.ofReal_le_ofReal ?_
    set M := seqDecreasingRearrangement x m
    by_cases hM : M ≤ 0
    · exact hM.trans (div_nonneg zero_le_one (Real.rpow_nonneg hA_pos.le _))
    push Not at hM
    let y : ℕ → ℝ := fun j ↦ ‖x (σ j)‖; let u : ℕ → ℝ := fun j ↦ ‖x (σ j) / Ψ (σ j)‖
    have hy_eq : ∀ j, y j = a j * u j := fun j ↦ by
      dsimp [y, u, a]; rw [← hσ j, ← norm_mul, mul_div_cancel₀ _ (hΨ_ne (σ j))]
    have hy_lim : Tendsto y cofinite (𝓝 0) := hx_lim.comp σ.injective.tendsto_cofinite
    have hM_eq : TauCeti.decreasingRearrangement y m = M := by
      dsimp [y, M]; rw [seqDecreasingRearrangement_def]
      exact decreasingRearrangement_comp_equiv σ (fun i ↦ ‖x i‖)
        hx_lim.bddAbove_range_of_cofinite m
    obtain ⟨g, hg⟩ := exists_distinct_indices_rearrangement (fun _ ↦ norm_nonneg _) hy_lim
      (by omega : 0 < m + 1) (by rw [Nat.add_sub_cancel, hM_eq]; exact hM)
    have hy_ge_M : ∀ k : Fin (m + 1), M ≤ y (g k) := fun k ↦ by
      change M ≤ ‖x (σ (g k))‖; rw [hg k, ← hM_eq]
      exact TauCeti.antitone_decreasingRearrangement (Nat.le_of_lt_succ k.2)
    have hMqA : M ^ q.toReal * A ≤ 1 := by
      calc M ^ q.toReal * A
          = ∑ k ∈ Finset.range (m + 1), a k ^ (-q.toReal) * M ^ q.toReal := by
            rw [← Finset.sum_mul, mul_comm]
        _ ≤ ∑ k : Fin (m + 1), a (g k) ^ (-q.toReal) * M ^ q.toReal :=
            sum_ordered_antitone_le_sum_distinct ha_anti ha_pos hq_pos
              (fun _ _ _ ↦ le_rfl) (fun _ ↦ Real.rpow_nonneg hM.le _) g
        _ ≤ ∑ k : Fin (m + 1), a (g k) ^ (-q.toReal) * y (g k) ^ q.toReal :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hM.le (hy_ge_M k) hq_pos.le) (Real.rpow_nonneg (ha_pos _).le _)
        _ = ∑ k : Fin (m + 1), u (g k) ^ q.toReal := Finset.sum_congr rfl fun k _ ↦ by
            rw [hy_eq (g k)]; exact rpow_neg_mul_mul_rpow (ha_pos _) (norm_nonneg _)
        _ ≤ 1 := by
            have hsum_img : ∑ k : Fin (m + 1), u (g k) ^ q.toReal =
                ∑ n ∈ Finset.univ.image g, u n ^ q.toReal :=
              (Finset.sum_image (s := Finset.univ) (f := fun n ↦ u n ^ q.toReal)
                (fun a _ b _ hab ↦ g.injective hab)).symm
            rw [hsum_img]; exact sum_norm_div_rpow_le_one hq0 hq hx σ (Finset.univ.image g)
    have hM_le : M ^ q.toReal ≤ 1 / A := (le_div_iff₀ hA_pos).mpr hMqA
    calc M = (M ^ q.toReal) ^ (1 / q.toReal) := by
          rw [← Real.rpow_mul hM.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
      _ ≤ (1 / A) ^ (1 / q.toReal) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hM.le _) hM_le (by positivity)
      _ = 1 / A ^ (1 / q.toReal) := by rw [Real.div_rpow zero_le_one hA_pos.le, Real.one_rpow]
  · let c : ℝ := 1 / A ^ (1 / q.toReal)
    have hc_pos : 0 < c := div_pos zero_lt_one (Real.rpow_pos_of_pos hA_pos _)
    have hc_bal : c ^ q.toReal * A ≤ 1 := by
      dsimp [c]; rw [Real.div_rpow zero_le_one (Real.rpow_nonneg hA_pos.le _), Real.one_rpow,
        ← Real.rpow_mul hA_pos.le, one_div_mul_cancel hq_pos.ne', Real.rpow_one,
        one_div_mul_cancel hA_pos.ne']
    let x₀ : ι → ℂ := fun i ↦ if σ.symm i < m + 1 then Ψ i * ((c / a (σ.symm i) : ℝ) : ℂ) else 0
    refine le_iSup_of_le (⟨x₀, mem_weightedSeqBall_of_fin_prefix hq0 hq hΨ_ne σ (m + 1)
      hc_pos ha_pos hc_bal⟩ : weightedSeqBall q Ψ) ?_
    have hx₀_lim := tendsto_norm_of_fin_prefix hΨ_lim σ (m + 1) hc_pos ha_pos ha_anti
    rw [bestNTermSeqError_top m hx₀_lim,
      seqDecreasingRearrangement_fin_prefix hΨ_lim σ hσ (m + 1) hc_pos ha_pos ha_anti m,
      ite_eq_left_iff.mpr (by simp)]

private theorem bestNTermSeqClassError_weightedSeqBall_top {ι : Type*} [DecidableEq ι]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (m : ℕ) {Ψ : ι → ℂ} (hΨ_ne : ∀ i, Ψ i ≠ 0) :
    bestNTermSeqClassError p m (weightedSeqBall ∞ Ψ) = bestNTermSeqError p m Ψ := by
  have hΨ_mem : Ψ ∈ weightedSeqBall ∞ Ψ := by
    rw [mem_weightedSeqBall_iff]; refine ⟨fun _ h ↦ h, ?_⟩
    rw [seqLpNorm_top]; exact iSup_le fun i ↦ by simp [div_self (hΨ_ne i)]
  rw [bestNTermSeqClassError_def]
  apply le_antisymm
  · refine iSup_le fun ⟨x, hx⟩ ↦ ?_
    rw [mem_weightedSeqBall_iff] at hx
    have hle_Ψ : ∀ i, ‖x i‖ₑ ≤ ‖Ψ i‖ₑ := fun i ↦ by
      have hdiv : ‖x i / Ψ i‖ₑ ≤ 1 :=
        (enorm_le_seqLpNorm ENNReal.top_ne_zero (fun j ↦ x j / Ψ j) i).trans hx.2
      rw [show ‖x i‖ₑ = ‖Ψ i‖ₑ * ‖x i / Ψ i‖ₑ by rw [← eNorm_mul, mul_div_cancel₀ _ (hΨ_ne i)]]
      exact mul_le_of_le_one_right' hdiv
    rw [bestNTermSeqError_def, bestNTermSeqError_def]; refine iInf_mono fun ⟨γ, _⟩ ↦ ?_
    simp_rw [coordSubspaceSeqError_eq_coordProjSeqError hp0, coordProjSeqError_def]
    exact seqLpNorm_mono_norm hp0 fun i ↦ by by_cases hi : i ∈ γ <;> simp [hi, hle_Ψ i]
  · exact le_iSup (fun x : weightedSeqBall ∞ Ψ ↦ bestNTermSeqError p m x.1) ⟨Ψ, hΨ_mem⟩

/-- Best $m$-term approximation error of `weightedSeqBall ∞ Ψ` when `0 < p < ∞`. -/
theorem bestNTermSeqClassError_top_of_gt {ι : Type*} [DecidableEq ι]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) (m : ℕ)
    {Ψ : ι → ℂ} (hΨ_lim : Tendsto (fun i ↦ ‖Ψ i‖) cofinite (𝓝 0)) (hΨ_ne : ∀ i, Ψ i ≠ 0) :
    bestNTermSeqClassError p m (weightedSeqBall ∞ Ψ) =
      (∑' j, ENNReal.ofReal (seqDecreasingRearrangement Ψ (m + j)) ^ p.toReal) ^ (1 / p.toReal) :=
  (bestNTermSeqClassError_weightedSeqBall_top hp0 m hΨ_ne).trans
    (bestNTermSeqError_eq_tsum hp0 hp m hΨ_lim)

/-- Best $m$-term approximation error of `weightedSeqBall ∞ Ψ` in $\ell^\infty$. -/
theorem bestNTermSeqClassError_top_top {ι : Type*} [DecidableEq ι]
    (m : ℕ) {Ψ : ι → ℂ} (hΨ_lim : Tendsto (fun i ↦ ‖Ψ i‖) cofinite (𝓝 0)) (hΨ_ne : ∀ i, Ψ i ≠ 0) :
    bestNTermSeqClassError ∞ m (weightedSeqBall ∞ Ψ) =
      ENNReal.ofReal (seqDecreasingRearrangement Ψ m) :=
  (bestNTermSeqClassError_weightedSeqBall_top ENNReal.top_ne_zero m hΨ_ne).trans
    (bestNTermSeqError_top m hΨ_lim)

/-! ### 3. Non-Vacuity Witness on $\mathbb{Z}$ -/

/-- Dyadic weight sequence $\Psi_k = 2^{-|k|}$ on `ℤ`. -/
noncomputable def dyadicIntWeight (k : ℤ) : ℂ := (2 : ℂ) ^ (-|k|)

theorem dyadicIntWeight_def (k : ℤ) : dyadicIntWeight k = (2 : ℂ) ^ (-|k|) := by rfl

@[simp, grind =]
theorem dyadicIntWeight_apply (k : ℤ) : dyadicIntWeight k = (2 : ℂ) ^ (-|k|) := by rfl

theorem norm_dyadicIntWeight (k : ℤ) : ‖dyadicIntWeight k‖ = (1 / 2 : ℝ) ^ k.natAbs := by
  have habs : -|k| = -(k.natAbs : ℤ) := by cases k <;> simp [Int.negSucc_eq]
  rw [dyadicIntWeight_apply, norm_zpow, Complex.norm_ofNat, habs, zpow_neg, zpow_natCast,
    ← inv_pow, one_div]

theorem dyadicIntWeight_ne_zero (k : ℤ) : dyadicIntWeight k ≠ 0 := zpow_ne_zero _ (by norm_num)

theorem tendsto_norm_dyadicIntWeight :
    Tendsto (fun k : ℤ ↦ ‖dyadicIntWeight k‖) cofinite (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ Eventually.of_forall fun k ↦ ha.trans_le (norm_nonneg _), fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  have hfin : {k : ℤ | k.natAbs ≤ N}.Finite :=
    (Finset.finite_toSet (Finset.Icc (-(N : ℤ)) (N : ℤ))).subset fun k hk ↦ by
      rw [Set.mem_ofPred_eq] at hk; rw [Finset.mem_coe, Finset.mem_Icc]; omega
  rw [Filter.eventually_cofinite]; refine hfin.subset fun k hk ↦ ?_
  rw [Set.mem_ofPred_eq] at hk ⊢; by_contra! hgt; rw [norm_dyadicIntWeight] at hk
  linarith [pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hgt.le]

theorem summable_norm_dyadicIntWeight_rpow {r : ℝ} (hr : 0 < r) :
    Summable (fun k : ℤ ↦ ‖dyadicIntWeight k‖ ^ r) := by
  simp_rw [fun k : ℤ ↦ show ‖dyadicIntWeight k‖ ^ r = ((1 / 2 : ℝ) ^ r) ^ k.natAbs by
    rw [norm_dyadicIntWeight, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]]
  have hsum_nat : Summable (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ r) ^ n) :=
    summable_geometric_of_lt_one (by positivity) (Real.rpow_lt_one (by norm_num) (by norm_num) hr)
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hsum_nat.congr fun _ ↦ by simp, by simpa using hsum_nat⟩

theorem seqDecreasingRearrangement_dyadicIntWeight_zero :
    seqDecreasingRearrangement dyadicIntWeight 0 = 1 := by
  rw [seqDecreasingRearrangement_def]; refine le_antisymm
    (TauCeti.decreasingRearrangement_le_of_card_le zero_le_one (s := ∅) (by simp) fun k _ ↦ by
      rw [norm_dyadicIntWeight]; exact pow_le_one₀ (by norm_num) (by norm_num))
    (TauCeti.le_decreasingRearrangement tendsto_norm_dyadicIntWeight.bddAbove_range_of_cofinite
      (s := {0}) (by simp) fun k hk ↦ by rw [Finset.mem_singleton] at hk; subst hk; simp)

theorem seqDecreasingRearrangement_dyadicIntWeight_one :
    seqDecreasingRearrangement dyadicIntWeight 1 = 1 / 2 := by
  rw [seqDecreasingRearrangement_def]; refine le_antisymm
    (TauCeti.decreasingRearrangement_le_of_card_le (by norm_num) (s := {0}) (by simp) fun k hk ↦ by
      rw [Finset.mem_singleton] at hk; rw [norm_dyadicIntWeight]
      exact (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (Int.natAbs_pos.mpr hk)).trans_eq (pow_one _))
    (TauCeti.le_decreasingRearrangement tendsto_norm_dyadicIntWeight.bddAbove_range_of_cofinite
      (s := {0, 1}) (by simp) fun k hk ↦ by
        rcases Finset.mem_insert.mp hk with rfl | hk1
        · rw [norm_dyadicIntWeight]; norm_num
        · rw [Finset.mem_singleton] at hk1; subst hk1; simp)

theorem coordWidth_dyadicIntWeight_two_one :
    coordSubspaceSeqWidth 2 1 (weightedSeqBall 2 dyadicIntWeight) = ENNReal.ofReal (1 / 2) := by
  rw [(coordWidth_weightedSeqBall_of_le (by norm_num) le_rfl 1
    tendsto_norm_dyadicIntWeight dyadicIntWeight_ne_zero).1,
    seqDecreasingRearrangement_dyadicIntWeight_one]

theorem coordWidth_dyadicIntWeight_one_two :
    coordSubspaceSeqWidth 1 1 (weightedSeqBall 2 dyadicIntWeight) =
      (∑' j, ENNReal.ofReal (seqDecreasingRearrangement dyadicIntWeight (1 + j)) ^
        ((1 : ℝ≥0∞).toReal * (2 : ℝ≥0∞).toReal / ((2 : ℝ≥0∞).toReal - (1 : ℝ≥0∞).toReal))) ^
        (((2 : ℝ≥0∞).toReal - (1 : ℝ≥0∞).toReal) / ((1 : ℝ≥0∞).toReal * (2 : ℝ≥0∞).toReal)) :=
  (coordWidth_weightedSeqBall_of_lt one_ne_zero (by norm_num) ENNReal.ofNat_ne_top 1
    tendsto_norm_dyadicIntWeight dyadicIntWeight_ne_zero
    (summable_norm_dyadicIntWeight_rpow (by norm_num))).1

theorem bestNTermSeqClassError_dyadicIntWeight_top_top :
    bestNTermSeqClassError ∞ 1 (weightedSeqBall ∞ dyadicIntWeight) = ENNReal.ofReal (1 / 2) := by
  rw [bestNTermSeqClassError_top_top 1 tendsto_norm_dyadicIntWeight dyadicIntWeight_ne_zero,
    seqDecreasingRearrangement_dyadicIntWeight_one]

end Approximation
