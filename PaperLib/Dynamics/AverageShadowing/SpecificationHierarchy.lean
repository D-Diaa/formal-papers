module

public import PaperLib.Dynamics.AverageShadowing.BesicovitchMetric
public import PaperLib.Dynamics.AverageShadowing.ChainFactors

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Specification Hierarchy, Chain Mixing, and Besicovitch Completeness

Relationships among specification properties, asymptotic average shadowing (AASP), average
shadowing (ASP), chain mixing, and Besicovitch completeness:

1. **Kulczycki–Kwietniak–Oprocha equivalence (`[KKO14, Thm. 3.6]`)**:
   - `Dynamics.HasAvgShadowing.pseudoOrbit_avgShadowing`,
   - `Dynamics.exists_deltaPseudoOrbit_besicovitchDist_lt_of_isChainMixing`,
   - `Dynamics.hasAvgShadowing_iff_pseudoOrbit_of_isChainMixing`.
2. **AASP, ASP, and chain mixing**:
   - `Dynamics.HasAsymptoticAvgShadowing.hasAvgShadowing`,
   - `Dynamics.HasAvgShadowing.isChainMixing`,
   - `Dynamics.HasAsymptoticAvgShadowing.isChainMixing`.
3. **Besicovitch completeness (`[CT, Thm. 4.5]`)**:
   - `Dynamics.IsBesicovitchComplete` with `_def` and `@[simp, grind =] _iff` lemmas,
   - `Dynamics.HasAsymptoticAvgShadowing.isBesicovitchComplete`,
   - `Dynamics.hasAsymptoticAvgShadowing_iff_isBesicovitchComplete_and_hasAvgShadowing`.
4. **Concrete positive and sharpness witnesses**:
   - `Dynamics.isBesicovitchComplete_not_bool`, `Dynamics.not_isBesicovitchComplete_id_Ioo`,
   - `Dynamics.hasShadowing_not_bool`, `Dynamics.not_isChainMixing_not_bool`,
   - `Dynamics.not_hasAvgShadowing_not_bool`, `Dynamics.not_hasAsymptoticAvgShadowing_not_bool`.

Specification-to-AASP implications and weighted shift witnesses live in
`PaperLib.Dynamics.AverageShadowing.SpecificationToShadowing`.
-/

@[expose] public section

namespace Dynamics

open PaperLib.Dynamics
open Filter
open scoped Topology

/-! ### Shared density and Cesàro helpers -/

section Helpers

private lemma upperAsymptoticDensity_le_of_avg_lt {X : Type*} [PseudoMetricSpace X] (a b : ℕ → X)
    {δ ρ : ℝ} (hδ : 0 < δ) (N : ℕ) (hN1 : 1 ≤ N)
    (hN : ∀ n ≥ N, (∑ j ∈ Finset.range n, dist (a j) (b j)) / (n : ℝ) < δ * ρ) :
    upperAsymptoticDensity {j : ℕ | δ ≤ dist (a j) (b j)} ≤ ρ := by
  rw [upperAsymptoticDensity_def]
  refine limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun _ ↦
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le hN1 hn)
  classical
  have hm := markov_filter_card_mul_le_sum (u := fun j ↦ dist (a j) (b j))
    (fun _ ↦ dist_nonneg) δ n
  have hcongr :
      (@Finset.filter ℕ (fun j ↦ j ∈ {j : ℕ | δ ≤ dist (a j) (b j)})
        (Classical.decPred _) (Finset.range n)).card =
        ((Finset.range n).filter (fun j ↦ δ ≤ dist (a j) (b j))).card :=
    congrArg Finset.card (@Finset.filter_congr_decidable ℕ (Finset.range n)
      (fun j ↦ δ ≤ dist (a j) (b j)) (Classical.decPred _) _)
  rw [hcongr, div_le_iff₀ hn_pos]
  have hlt : ∑ j ∈ Finset.range n, dist (a j) (b j) < δ * ρ * n := by
    linarith [(div_lt_iff₀ hn_pos).mp (hN n hn)]
  exact le_of_mul_le_mul_right
    (show (((Finset.range n).filter (fun j ↦ δ ≤ dist (a j) (b j))).card : ℝ) * δ ≤
      (ρ * n) * δ by linarith) hδ

/-- If the finite-horizon Cesàro average of `dist (a j) (b j)` tends to `0`, then for every
`δ > 0` the exceedance set `{j | δ ≤ dist (a j) (b j)}` has upper asymptotic density `0`. -/
lemma upperAsymptoticDensity_eq_zero_of_tendsto_cesaro {X : Type*} [PseudoMetricSpace X]
    {a b : ℕ → X}
    (htend : Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, dist (a j) (b j)) / (n : ℝ)) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    upperAsymptoticDensity {j : ℕ | δ ≤ dist (a j) (b j)} = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (upperAsymptoticDensity_nonneg _)
  rw [zero_add]; obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (δ * ε) (mul_pos hδ hε)
  exact upperAsymptoticDensity_le_of_avg_lt a b hδ (max N 1) (le_max_right _ _) fun n hn ↦ by
    have h := hN n (le_trans (le_max_left _ _) hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (avg_dist_nonneg _ _ n)] at h

/-- On any bounded pseudometric space, vanishing Besicovitch distance implies Cesàro convergence to
`0`. -/
lemma tendsto_cesaro_zero_of_besicovitchDist_eq_zero {X : Type*} [PseudoMetricSpace X]
    [BoundedSpace X] {a b : ℕ → X} (h : besicovitchDist a b = 0) :
    Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, dist (a j) (b j)) / (n : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε; rw [besicovitchDist_def] at h
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt
    (show limsup (fun n : ℕ ↦ (∑ j ∈ Finset.range n, dist (a j) (b j)) / (n : ℝ)) atTop < ε by
      linarith) (avg_dist_isBoundedUnder a b))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (avg_dist_nonneg a b n)]; exact hN n hn

private lemma stage_mem_find {A : ℕ → ℕ} (hA0 : A 0 = 0) (hA : StrictMono A) (j : ℕ) :
    ∃ m : ℕ, A m ≤ j ∧ j < A (m + 1) := by
  classical
  have hex : ∃ m : ℕ, j < A (m + 1) :=
    ⟨j, lt_of_lt_of_le (Nat.lt_succ_self j) (hA.id_le (j + 1))⟩
  have hspec := Nat.find_spec hex; generalize hm : Nat.find hex = m at hspec ⊢
  cases m with
  | zero => exact ⟨0, by rw [hA0]; exact Nat.zero_le j, hspec⟩
  | succ m' => exact ⟨m' + 1, Nat.le_of_not_lt (Nat.find_min hex (by rw [hm]; omega)), hspec⟩

private lemma stage_unique {A : ℕ → ℕ} (hA : StrictMono A) {j m₁ m₂ : ℕ}
    (h1 : A m₁ ≤ j ∧ j < A (m₁ + 1)) (h2 : A m₂ ≤ j ∧ j < A (m₂ + 1)) : m₁ = m₂ := by
  rcases lt_trichotomy m₁ m₂ with h | rfl | h
  · exact absurd (lt_of_lt_of_le h1.2 (hA.monotone (Nat.succ_le_of_lt h))) (not_lt_of_ge h2.1)
  · rfl
  · exact absurd (lt_of_lt_of_le h2.2 (hA.monotone (Nat.succ_le_of_lt h))) (not_lt_of_ge h1.1)

private lemma limsup_avg_cobounded {X : Type*} [PseudoMetricSpace X] (a b : ℕ → X) :
    atTop.IsCoboundedUnder (· ≤ ·)
      (fun n : ℕ ↦ (∑ j ∈ Finset.range n, dist (a j) (b j)) / (n : ℝ)) :=
  IsCoboundedUnder.of_frequently_ge (a := 0) (Eventually.of_forall (avg_dist_nonneg _ _)).frequently

private lemma sum_Ico_one_div_two_pow_le (m₀ k : ℕ) :
    ∑ t ∈ Finset.Ico m₀ k, (1 / 2 : ℝ) ^ (t + 2) ≤ (1 / 2 : ℝ) ^ (m₀ + 1) := by
  have hstep : ∀ a b : ℕ, ∑ i ∈ Finset.range b, (1 / 2 : ℝ) ^ (a + i + 2) =
      (1 / 2 : ℝ) ^ (a + 1) - (1 / 2 : ℝ) ^ (a + b + 1) := fun a b ↦ by
    induction b with
    | zero => simp
    | succ b ih => rw [Finset.sum_range_succ, ih]; ring
  rcases le_or_gt k m₀ with hle | hlt
  · rw [Finset.Ico_eq_empty_of_le hle, Finset.sum_empty]; positivity
  · rw [Finset.sum_Ico_eq_sum_range]
    calc ∑ x ∈ Finset.range (k - m₀), (1 / 2 : ℝ) ^ (m₀ + x + 2)
        = (1 / 2 : ℝ) ^ (m₀ + 1) - (1 / 2 : ℝ) ^ (m₀ + (k - m₀) + 1) := hstep m₀ (k - m₀)
      _ ≤ (1 / 2 : ℝ) ^ (m₀ + 1) := sub_le_self _ (by positivity)

private lemma one_div_two_pow_le_one_div (n : ℕ) :
    (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / ((n : ℝ) + 1) := by
  rw [one_div, inv_pow, one_div]
  exact inv_anti₀ (by positivity)
    (by exact_mod_cast (Nat.lt_pow_self one_lt_two (n := n + 1)).le)

private lemma dist_le_sum_Ico {X : Type*} [PseudoMetricSpace X] (f : ℕ → X) {a b : ℕ}
    (hab : a ≤ b) : dist (f a) (f b) ≤ ∑ t ∈ Finset.Ico a b, dist (f t) (f (t + 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega)]
    exact (dist_triangle (f a) (f (a + d)) (f (a + d + 1))).trans (add_le_add ih le_rfl)

private lemma one_div_two_pow_sub_one_le_three_div : ∀ m : ℕ, 1 ≤ m →
    (1 / 2 : ℝ) ^ (m - 1) ≤ 3 / (m : ℝ)
  | 0, hm => absurd hm (by omega)
  | 1, _ => by norm_num
  | m + 2, _ => by
    have ih := one_div_two_pow_sub_one_le_three_div (m + 1) (by omega)
    have hcast : ((m + 2 : ℕ) : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    rw [show m + 2 - 1 = (m + 1 - 1) + 1 by omega, pow_succ]
    calc (1 / 2 : ℝ) ^ (m + 1 - 1) * (1 / 2 : ℝ)
        ≤ (3 / ((m + 1 : ℕ) : ℝ)) * (1 / 2 : ℝ) := by gcongr
      _ = 3 / (2 * ((m + 1 : ℕ) : ℝ)) := by ring
      _ ≤ 3 / ((m + 2 : ℕ) : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hcast

private lemma IsFiniteDeltaChain.snoc {X : Type*} [PseudoMetricSpace X] {T : X → X} {δ : ℝ}
    {m : ℕ} {z : ℕ → X} (hz : IsFiniteDeltaChain T δ m z) {v : X} (hv : dist (T (z m)) v ≤ δ) :
    IsFiniteDeltaChain T δ (m + 1) (fun k ↦ if k ≤ m then z k else v) := fun k hk ↦ by
  by_cases hkm : k < m
  · simp only [show k ≤ m by omega, show k + 1 ≤ m by omega, ↓reduceIte]; exact hz k hkm
  · obtain rfl : k = m := by omega
    simpa only [le_rfl, show ¬ k + 1 ≤ k by omega, ↓reduceIte] using hv

end Helpers

/-! ### Kulczycki–Kwietniak–Oprocha equivalence (`[KKO14, Thm. 3.6]`) -/

section PseudoOrbitEquivalence

/-- Average shadowing implies pseudo-orbit average shadowing. -/
theorem HasAvgShadowing.pseudoOrbit_avgShadowing {X : Type*} [PseudoMetricSpace X] {T : X → X}
    (hT : HasAvgShadowing T) :
    ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, IsDeltaPseudoOrbit T δ x →
      ∃ z : X,
        atTop.IsBoundedUnder (· ≤ ·)
          (fun n : ℕ ↦ (∑ j ∈ Finset.range n, dist (T^[j] z) (x j)) / (n : ℝ)) ∧
        limsup (fun n : ℕ ↦ (∑ j ∈ Finset.range n, dist (T^[j] z) (x j)) / (n : ℝ))
          atTop < ε :=
  fun ε hε ↦ let ⟨δ, hδ, hsh⟩ := hT ε hε; ⟨δ, hδ, fun x hx ↦ hsh x hx.isDeltaAvgPseudoOrbit⟩

/-- Fixed-block chain-splicing lemma: under chain mixing on a bounded pseudometric space, any
sequence whose `δ₀`-defect set has small upper asymptotic density is within Besicovitch distance
`< θ` of a true `δ₀`-pseudo-orbit. -/
theorem exists_deltaPseudoOrbit_besicovitchDist_lt_of_isChainMixing {X : Type*}
    [PseudoMetricSpace X] [BoundedSpace X] {T : X → X} (hcm : IsChainMixing T)
    {δ₀ θ : ℝ} (hδ₀ : 0 < δ₀) (hθ : 0 < θ) :
    ∃ η > 0, ∀ x : ℕ → X,
      upperAsymptoticDensity {j : ℕ | δ₀ ≤ dist (T (x j)) (x (j + 1))} < η →
      ∃ y : ℕ → X, IsDeltaPseudoOrbit T δ₀ y ∧ besicovitchDist x y < θ := by
  classical
  obtain ⟨M, hM1, hcm'⟩ := hcm (δ₀ / 2) (half_pos hδ₀)
  let D : ℝ := Metric.diam (Set.univ : Set X); have hD : 0 ≤ D := Metric.diam_nonneg
  have hbd : ∀ a b : X, dist a b ≤ D := fun a b ↦
    Metric.dist_le_diam_of_mem (Bornology.isBounded_univ.mpr inferInstance)
      (Set.mem_univ a) (Set.mem_univ b)
  obtain ⟨K, hK⟩ := exists_nat_gt ((M : ℝ) * (D + 1) / (θ / 4))
  let B : ℕ := max (2 * M) K; have hBM : 2 * M ≤ B := le_max_left _ _; have hB : 1 ≤ B := by omega
  have hB_real : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hMB_lt : (M : ℝ) * (D + 1) / (B : ℝ) < θ / 4 := by
    rw [div_lt_iff₀ hB_real]
    have hK_lt := lt_of_lt_of_le hK (Nat.cast_le.mpr (le_max_right (2 * M) K))
    linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < θ / 4)).mp hK_lt]
  let η : ℝ := θ / (4 * (B : ℝ) * (D + 1))
  refine ⟨η, by positivity, fun x hx ↦ ?_⟩
  let good : ℕ → Prop := fun q ↦ ∀ r < B - M, dist (T (x (q * B + r))) (x (q * B + r + 1)) < δ₀
  choose c hc0 hcM hc using fun q ↦ hcm' (x (q * B + (B - M))) (x ((q + 1) * B)) M le_rfl
  choose d hd0 hdB hd using fun q ↦ hcm' (x (q * B)) (x ((q + 1) * B)) B (by omega)
  let y : ℕ → X := fun j ↦
    if good (j / B) then (if j % B < B - M then x j else c (j / B) (j % B - (B - M)))
    else d (j / B) (j % B)
  have hy_start : ∀ q : ℕ, y (q * B) = x (q * B) := fun q ↦ by
    dsimp only [y]; rw [Nat.mul_div_left q hB, Nat.mul_mod_left q B]
    split_ifs <;> first | rfl | omega | exact hd0 q
  have hy_po : IsDeltaPseudoOrbit T δ₀ y := fun j ↦ by
    let q := j / B; let r := j % B; have hr_lt : r < B := Nat.mod_lt j hB
    have hj_eq : q * B + r = j := by rw [mul_comm]; exact Nat.div_add_mod j B
    by_cases hr1 : r + 1 < B
    · have hj1_div : (j + 1) / B = q := by
        rw [← hj_eq, mul_comm q B, add_assoc, Nat.mul_add_div hB, Nat.div_eq_of_lt hr1, add_zero]
      have hj1_mod : (j + 1) % B = r + 1 := by
        rw [← hj_eq, mul_comm q B, add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hr1]
      dsimp only [y]; rw [hj1_div, hj1_mod]
      change dist (T (if good q then if r < B - M then x j else c q (r - (B - M)) else d q r))
        (if good q then if r + 1 < B - M then x (j + 1) else c q (r + 1 - (B - M))
         else d q (r + 1)) < δ₀
      split_ifs with hg h1 h2
      · rw [← hj_eq, add_assoc]; exact hg r h1
      · have hr_eq : r + 1 = B - M := by omega
        rw [hr_eq, Nat.sub_self, hc0 q, ← hj_eq, show q * B + (B - M) = q * B + r + 1 by omega]
        exact hg r h1
      · omega
      · rw [show r + 1 - (B - M) = (r - (B - M)) + 1 by omega]
        exact (isFiniteDeltaChain_iff.mp (hc q) (r - (B - M)) (by omega)).trans_lt
          (half_lt_self hδ₀)
      · exact (isFiniteDeltaChain_iff.mp (hd q) r hr_lt).trans_lt (half_lt_self hδ₀)
    · have hr_eq : r = B - 1 := by omega
      rw [show j + 1 = (q + 1) * B by rw [← hj_eq, hr_eq, Nat.add_mul, one_mul]; omega,
        hy_start (q + 1)]
      dsimp only [y]
      change dist (T (if good q then if r < B - M then x j else c q (r - (B - M)) else d q r))
        (x ((q + 1) * B)) < δ₀
      split_ifs with hg h1
      · omega
      · rw [show r - (B - M) = M - 1 by omega, ← hcM q, show M = (M - 1) + 1 by omega]
        exact (isFiniteDeltaChain_iff.mp (hc q) (M - 1) (by omega)).trans_lt (half_lt_self hδ₀)
      · rw [hr_eq, ← hdB q, show B = (B - 1) + 1 by omega]
        exact (isFiniteDeltaChain_iff.mp (hd q) (B - 1) (by omega)).trans_lt (half_lt_self hδ₀)
  refine ⟨y, hy_po, ?_⟩
  let A : Set ℕ := {j : ℕ | δ₀ ≤ dist (T (x j)) (x (j + 1))}
  rw [upperAsymptoticDensity_def] at hx
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hx (isBoundedUnder_of
    ⟨1, fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn; · simp
      change ((@Finset.filter ℕ (fun k ↦ k ∈ A) (Classical.decPred _) (Finset.range n)).card : ℝ) /
        (n : ℝ) ≤ 1
      rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
      exact_mod_cast (@Finset.card_filter_le ℕ (Finset.range n) (fun k ↦ k ∈ A)
        (Classical.decPred _)).trans_eq (Finset.card_range n)⟩))
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((M + B : ℝ) * (D + 1) / (θ / 4))
  let N : ℕ := max N₀ (max N₁ 1)
  have havg_le : ∀ n ≥ N, (∑ j ∈ Finset.range n, dist (x j) (y j)) / (n : ℝ) ≤ 4 * θ / 5 := by
    intro n hn
    have hn_pos : 0 < n := by omega
    have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    let badA := (@Finset.filter ℕ (fun j ↦ j ∈ A) (Classical.decPred _) (Finset.range n))
    let badQ := (Finset.range (n / B)).filter (fun q ↦ ¬ good q)
    let bad := (Finset.range n).filter (fun j ↦ B - M ≤ j % B) ∪ Finset.Ico ((n / B) * B) n ∪
      (Finset.range n).filter (fun j ↦ j / B < n / B ∧ ¬ good (j / B))
    have hex_bad : ∀ q, q ∈ badQ → ∃ r < B - M, q * B + r ∈ badA ∧ (q * B + r) / B = q := by
      intro q hq; rw [Finset.mem_filter, Finset.mem_range] at hq
      have hng := hq.2; dsimp only [good] at hng; push Not at hng; obtain ⟨r, hr1, hr2⟩ := hng
      have hmul : (n / B) * B ≤ n := Nat.div_mul_le_self n B
      have hqb : (q + 1) * B ≤ (n / B) * B := Nat.mul_le_mul_right B hq.1
      rw [Nat.add_mul, one_mul] at hqb
      exact ⟨r, hr1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hr2⟩, by
        rw [mul_comm q B, Nat.mul_add_div hB, Nat.div_eq_of_lt (by omega), add_zero]⟩
    let r_of : ℕ → ℕ := fun q ↦ if hq : q ∈ badQ then (hex_bad q hq).choose else 0
    have hbadQ_le : badQ.card ≤ badA.card :=
      Finset.card_le_card_of_injOn (fun q ↦ q * B + r_of q) (fun q hq ↦ by
        have hq' : q ∈ badQ := hq
        simp only [Finset.mem_coe, r_of, dite_eq_left hq']; exact (hex_bad q hq').choose_spec.2.1)
        fun q₁ hq₁ q₂ hq₂ heq ↦ by
          have h1 := (hex_bad q₁ hq₁).choose_spec.2.2; have h2 := (hex_bad q₂ hq₂).choose_spec.2.2
          dsimp only at heq
          simp only [r_of, dite_eq_left (show q₁ ∈ badQ from hq₁),
            dite_eq_left (show q₂ ∈ badQ from hq₂)] at heq; rw [← h1, ← h2, heq]
    have htail_le : ((Finset.range n).filter (fun j ↦ B - M ≤ j % B)).card ≤ (n / B + 1) * M := by
      trans (Finset.range (n / B + 1) ×ˢ Finset.range M).card
      swap; · simp
      refine Finset.card_le_card_of_injOn (fun j ↦ (j / B, j % B - (B - M))) (fun j hj ↦ ?_)
        fun j₁ hj₁ j₂ hj₂ heq ↦ ?_
      · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj; have hm := Nat.mod_lt j hB
        exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Nat.div_le_div_right hj.1.le)),
          Finset.mem_range.mpr (by dsimp only [B] at hm ⊢; omega)⟩)
      · rw [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂
        have d1 := Nat.div_add_mod j₁ B; have d2 := Nat.div_add_mod j₂ B
        have e1 := congrArg Prod.fst heq; have e2 := congrArg Prod.snd heq
        dsimp only at e1 e2; have := hj₁.2; have := hj₂.2; rw [e1] at d1; omega
    have hrem_le : (Finset.Ico ((n / B) * B) n).card ≤ B := by
      rw [Nat.card_Ico]; have d := Nat.div_add_mod n B; rw [mul_comm] at d
      have hm := Nat.mod_lt n hB; omega
    have hblockBad_le :
        ((Finset.range n).filter (fun j ↦ j / B < n / B ∧ ¬ good (j / B))).card ≤
          badQ.card * B := by
      trans (badQ ×ˢ Finset.range B).card
      swap; · simp
      refine Finset.card_le_card_of_injOn (fun j ↦ (j / B, j % B)) (fun j hj ↦ ?_)
        fun j₁ _ j₂ _ heq ↦ ?_
      · rw [Finset.mem_coe, Finset.mem_filter] at hj
        exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hj.2.1, hj.2.2⟩, Finset.mem_range.mpr (Nat.mod_lt j hB)⟩)
      · have d1 := Nat.div_add_mod j₁ B; have d2 := Nat.div_add_mod j₂ B
        have e1 := congrArg Prod.fst heq; have e2 := congrArg Prod.snd heq
        dsimp only at e1 e2; rw [e1, e2] at d1; omega
    have hbad_card : bad.card ≤ (n / B + 1) * M + B + badA.card * B :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add htail_le hrem_le)) (hblockBad_le.trans (Nat.mul_le_mul_right B hbadQ_le)))
    have hA_lt : (badA.card : ℝ) / (n : ℝ) < η := hN₀ n (le_trans (le_max_left _ _) hn)
    have hdiv_M : ((n / B : ℕ) : ℝ) * (M : ℝ) / (n : ℝ) * D ≤ θ / 4 := by
      have h2 : ((n / B : ℕ) : ℝ) / (n : ℝ) ≤ 1 / (B : ℝ) := by
        rw [div_le_div_iff₀ hn_real hB_real, one_mul]; exact_mod_cast Nat.div_mul_le_self n B
      calc ((n / B : ℕ) : ℝ) * (M : ℝ) / (n : ℝ) * D
          = (((n / B : ℕ) : ℝ) / (n : ℝ)) * ((M : ℝ) * D) := by ring
        _ ≤ (1 / (B : ℝ)) * ((M : ℝ) * (D + 1)) :=
            mul_le_mul h2 (by nlinarith) (by positivity) (by positivity)
        _ = (M : ℝ) * (D + 1) / (B : ℝ) := by ring
        _ ≤ θ / 4 := hMB_lt.le
    have hconst_lt : ((M + B : ℝ) / (n : ℝ)) * D ≤ θ / 4 := by
      have hn_gt := lt_of_lt_of_le hN₁ (Nat.cast_le.mpr (by omega : N₁ ≤ n))
      have hn_mul : (M + B : ℝ) * (D + 1) < (θ / 4) * (n : ℝ) := by
        linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < θ / 4)).mp hn_gt]
      rw [div_mul_eq_mul_div]
      exact (div_le_div_of_nonneg_right (by nlinarith) hn_real.le).trans
        ((div_le_iff₀ hn_real).mpr hn_mul.le)
    have hA_mul : ((badA.card : ℝ) * (B : ℝ) / (n : ℝ)) * D ≤ θ / 4 := by
      have h1 : (badA.card : ℝ) / (n : ℝ) * (B : ℝ) * D ≤ η * (B : ℝ) * (D + 1) := by
        have := mul_le_mul_of_nonneg_right hA_lt.le (by positivity : 0 ≤ (B : ℝ) * D)
        nlinarith [show 0 ≤ η by positivity, show 0 ≤ (B : ℝ) by positivity]
      have hηB : η * (B : ℝ) * (D + 1) = θ / 4 := by
        dsimp only [η]; field_simp [hB_real.ne', show D + 1 ≠ 0 by linarith]
      nlinarith [show (badA.card : ℝ) * (B : ℝ) / (n : ℝ) * D =
        (badA.card : ℝ) / (n : ℝ) * (B : ℝ) * D by ring]
    have hbad_div : (bad.card : ℝ) / (n : ℝ) * D ≤ 3 * θ / 4 := by
      have hnat' : (bad.card : ℝ) ≤ (((n / B + 1) * M + B + badA.card * B : ℕ) : ℝ) := by
        exact_mod_cast hbad_card
      push_cast at hnat'
      calc (bad.card : ℝ) / (n : ℝ) * D
          ≤ (((n / B : ℕ) : ℝ) * (M : ℝ) + (M + B : ℝ) + (badA.card : ℝ) * (B : ℝ)) /
              (n : ℝ) * D :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hn_real.le) hD
        _ = ((n / B : ℕ) : ℝ) * (M : ℝ) / (n : ℝ) * D + (M + B : ℝ) / (n : ℝ) * D +
              (badA.card : ℝ) * (B : ℝ) / (n : ℝ) * D := by ring
        _ ≤ 3 * θ / 4 := by linarith
    refine (avg_dist_lt_of_bad_ratio x y hn_pos bad hD le_rfl (fun j _ ↦ hbd _ _)
      (fun j hj hnot ↦ ?_) (r := (bad.card : ℝ) / (n : ℝ)) (θ := 4 * θ / 5) le_rfl
      (by linarith)).le
    have hntail : j % B < B - M := by
      by_contra! hge; exact hnot (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hge⟩)))
    have hnrem : j / B ≠ n / B := fun heq ↦ hnot (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by
        have d := Nat.div_add_mod j B; rw [mul_comm, heq] at d; omega, hj⟩)))
    have hgood_q : good (j / B) := by
      by_contra hng; exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hj, lt_of_le_of_ne (Nat.div_le_div_right hj.le) hnrem, hng⟩))
    dsimp only [y]; rw [ite_eq_left hgood_q, ite_eq_left hntail, dist_self]
  rw [besicovitchDist_def]
  exact (limsup_le_of_le (limsup_avg_cobounded x y)
    (eventually_atTop.mpr ⟨N, havg_le⟩)).trans_lt (by linarith)

/-- Kulczycki–Kwietniak–Oprocha equivalence (`[KKO14, Thm. 3.6]`): under chain mixing on a
bounded pseudometric space, average shadowing is equivalent to pseudo-orbit average shadowing. -/
theorem hasAvgShadowing_iff_pseudoOrbit_of_isChainMixing {X : Type*} [PseudoMetricSpace X]
    [BoundedSpace X] {T : X → X} (hcm : IsChainMixing T) :
    HasAvgShadowing T ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, IsDeltaPseudoOrbit T δ x →
        ∃ z : X,
          atTop.IsBoundedUnder (· ≤ ·)
            (fun n : ℕ ↦ (∑ j ∈ Finset.range n, dist (T^[j] z) (x j)) / (n : ℝ)) ∧
          limsup (fun n : ℕ ↦ (∑ j ∈ Finset.range n, dist (T^[j] z) (x j)) / (n : ℝ))
            atTop < ε := by
  refine ⟨fun h ↦ HasAvgShadowing.pseudoOrbit_avgShadowing h, fun hpo ε hε ↦ ?_⟩
  obtain ⟨δ₀, hδ₀, hsh⟩ := hpo (ε / 3) (by positivity)
  obtain ⟨η, hη, hsplice⟩ := exists_deltaPseudoOrbit_besicovitchDist_lt_of_isChainMixing
    hcm hδ₀ (show 0 < ε / 3 by positivity)
  refine ⟨δ₀ * (η / 2), by positivity, fun x hx ↦ ?_⟩
  obtain ⟨N, hN1, hN⟩ := hx
  have hdens : upperAsymptoticDensity {j : ℕ | δ₀ ≤ dist (T (x j)) (x (j + 1))} ≤ η / 2 :=
    upperAsymptoticDensity_le_of_avg_lt (fun j ↦ T (x j)) (fun j ↦ x (j + 1)) hδ₀ N hN1
      fun n hn ↦ by simpa only [add_zero] using hN n hn 0
  obtain ⟨y, hy_po, hy_bes⟩ := hsplice x (hdens.trans_lt (half_lt_self hη))
  obtain ⟨z, _hz_bdd, hz⟩ := hsh y hy_po
  refine ⟨z, avg_dist_isBoundedUnder _ _, ?_⟩
  have htri := besicovitchDist_triangle (fun j ↦ T^[j] z) y x
  rw [besicovitchDist_comm y x] at htri
  change besicovitchDist (fun j ↦ T^[j] z) x < ε
  change besicovitchDist (fun j ↦ T^[j] z) y < ε / 3 at hz; linarith

end PseudoOrbitEquivalence

/-! ### Asymptotic average shadowing, average shadowing, and chain mixing -/

section AASPtoASPandChainMixing

/-- On a compact pseudometric space, asymptotic average shadowing implies average shadowing for
every continuous self-map. -/
theorem HasAsymptoticAvgShadowing.hasAvgShadowing {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {T : X → X} (hT : Continuous T) (h : HasAsymptoticAvgShadowing T) :
    HasAvgShadowing T := by
  classical
  by_contra hnot; rw [hasAvgShadowing_iff] at hnot; push Not at hnot
  obtain ⟨ε₀, hε₀, hfail⟩ := hnot
  let D : ℝ := Metric.diam (Set.univ : Set X); have hD : 0 ≤ D := Metric.diam_nonneg
  have hbd : ∀ a b : X, dist a b ≤ D := fun a b ↦
    Metric.dist_le_diam_of_mem (Bornology.isBounded_univ.mpr inferInstance)
      (Set.mem_univ a) (Set.mem_univ b)
  choose xseq hx_apo hx_bad using fun k : ℕ ↦ hfail (1 / ((k : ℝ) + 1)) (by positivity)
  choose Nseq hN1 hNseq using hx_apo
  have hcompact_stage : ∀ (k Lmin : ℕ), ∃ Nbig : ℕ, Lmin ≤ Nbig ∧
      ∀ z : X, ∃ n, Lmin ≤ n ∧ n ≤ Nbig ∧
        (5 * ε₀ / 8) * (n : ℝ) < ∑ j ∈ Finset.range n, dist (T^[j] z) (xseq k j) := by
    intro k Lmin
    let U : ℕ → Set X := fun n ↦
      {z : X | (5 * ε₀ / 8) * (n : ℝ) < ∑ j ∈ Finset.range n, dist (T^[j] z) (xseq k j)}
    have hU_open : ∀ n : ℕ, IsOpen (U n) := fun n ↦ isOpen_lt continuous_const (by
      induction n with
      | zero => simp [continuous_const]
      | succ n ih =>
        simp only [Finset.sum_range_succ]; exact ih.add ((hT.iterate n).dist continuous_const))
    have hU_cov : (Set.univ : Set X) ⊆ ⋃ n : {n : ℕ // Lmin ≤ n}, U n.1 := fun z _ ↦ by
      have hbad := hx_bad k z (avg_dist_isBoundedUnder _ _)
      have hfreq : ∃ᶠ n in atTop,
          5 * ε₀ / 8 < (∑ j ∈ Finset.range n, dist (T^[j] z) (xseq k j)) / (n : ℝ) := by
        by_contra hnot'; rw [Filter.not_frequently] at hnot'
        linarith [limsup_le_of_le (limsup_avg_cobounded _ _)
          (hnot'.mono fun _ hn ↦ le_of_not_gt hn)]
      obtain ⟨n, hnL, hn_gt⟩ := Filter.frequently_atTop.mp hfreq (max Lmin 1)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      refine Set.mem_iUnion.mpr ⟨⟨n, le_trans (le_max_left _ _) hnL⟩, ?_⟩
      simpa [U] using (lt_div_iff₀ hn_pos).mp hn_gt
    obtain ⟨S, hS_sub⟩ := isCompact_univ.elim_finite_subcover (fun n : {n : ℕ // Lmin ≤ n} ↦ U n.1)
      (fun n ↦ hU_open n.1) hU_cov
    refine ⟨max Lmin (S.sup Subtype.val), le_max_left _ _, fun z ↦ ?_⟩
    obtain ⟨n, hnS, hzn⟩ := Set.mem_iUnion₂.mp (hS_sub (Set.mem_univ z))
    exact ⟨n.1, n.2, le_trans (Finset.le_sup hnS) (le_max_right _ _), hzn⟩
  let Lmin_of : ℕ → ℕ → ℕ := fun k prev ↦
    max (8 * prev) (max (Nseq k + 1) ((k + 2) * (prev + Nseq (k + 1) + 1) * (Nat.ceil D + 1)))
  let stepLen : ℕ → ℕ → ℕ := fun k prev ↦ (hcompact_stage k (Lmin_of k prev)).choose
  have hstepLen_ge : ∀ k prev : ℕ, Lmin_of k prev ≤ stepLen k prev :=
    fun k prev ↦ (hcompact_stage k _).choose_spec.1
  let A : ℕ → ℕ := fun k ↦ Nat.rec 0 (fun m prev ↦ prev + stepLen m prev) k
  have hA0 : A 0 = 0 := rfl; have hA_succ : ∀ m, A (m + 1) = A m + stepLen m (A m) := fun _ ↦ rfl
  have hA_strict : StrictMono A := strictMono_nat_of_lt_succ fun m ↦ by
    have : Nseq m + 1 ≤ stepLen m (A m) :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (hstepLen_ge m (A m)))
    rw [hA_succ]; omega
  let st : ℕ → ℕ := fun j ↦ (stage_mem_find hA0 hA_strict j).choose
  have hst : ∀ j, A (st j) ≤ j ∧ j < A (st j + 1) :=
    fun j ↦ (stage_mem_find hA0 hA_strict j).choose_spec
  have hst_unique : ∀ {j m : ℕ}, A m ≤ j → j < A (m + 1) → st j = m :=
    fun hm1 hm2 ↦ stage_unique hA_strict (hst _) ⟨hm1, hm2⟩
  let ξ : ℕ → X := fun j ↦ xseq (st j) (j - A (st j))
  have hξ_aapo : IsAsymptoticAvgPseudoOrbit T ξ := by
    rw [isAsymptoticAvgPseudoOrbit_iff, Metric.tendsto_atTop]; intro η hη
    obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt (show 0 < η / 4 by positivity)
    refine ⟨A (k₀ + 1), fun m hm ↦ ?_⟩
    have hm_pos : 0 < m := lt_of_lt_of_le (hA0 ▸ hA_strict (Nat.succ_pos k₀)) hm
    have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (avg_dist_nonneg _ _ m)]
    let k := st m; obtain ⟨hk1, hk2⟩ := hst m
    have hk_ge : k₀ + 1 ≤ k := by
      by_contra! hlt
      exact absurd (lt_of_le_of_lt hm (lt_of_lt_of_le hk2 (hA_strict.monotone hlt))) (lt_irrefl _)
    have hk_pos : 0 < k := by omega
    have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    have hsub : k - 1 + 1 = k := by omega
    have hAk_ge : (k + 1) * (A (k - 1) + Nseq k + 1) * (Nat.ceil D + 1) ≤ A k := by
      have h1 : (k - 1 + 2) * (A (k - 1) + Nseq (k - 1 + 1) + 1) * (Nat.ceil D + 1) ≤
          stepLen (k - 1) (A (k - 1)) :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (hstepLen_ge (k - 1) (A (k - 1))))
      have h2 := hA_succ (k - 1)
      have h1' : (k + 1) * (A (k - 1) + Nseq k + 1) * (Nat.ceil D + 1) ≤
          stepLen (k - 1) (A (k - 1)) := by rwa [show k - 1 + 2 = k + 1 by omega, hsub] at h1
      rw [hsub] at h2; exact le_trans h1' (by omega)
    have hsum_stage_prev :
        ∑ i ∈ Finset.Ico (A (k - 1)) (A k - 1), dist (T (ξ i)) (ξ (i + 1)) ≤
          (Nat.cast (R := ℝ) (A k)) / (k : ℝ) := by
      have hstep_ge : Nseq (k - 1) + 1 ≤ stepLen (k - 1) (A (k - 1)) :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (hstepLen_ge (k - 1) (A (k - 1))))
      have hlen_ge : Nseq (k - 1) ≤ stepLen (k - 1) (A (k - 1)) - 1 := by omega
      have hAk_eq : A k = A (k - 1) + stepLen (k - 1) (A (k - 1)) := by
        simpa only [hsub] using hA_succ (k - 1)
      rw [Finset.sum_Ico_eq_sum_range, show A k - 1 - A (k - 1) = stepLen (k - 1) (A (k - 1)) - 1
        by omega]
      have hcongr :
          ∑ r ∈ Finset.range (stepLen (k - 1) (A (k - 1)) - 1),
              dist (T (ξ (A (k - 1) + r))) (ξ (A (k - 1) + r + 1)) =
            ∑ r ∈ Finset.range (stepLen (k - 1) (A (k - 1)) - 1),
              dist (T (xseq (k - 1) r)) (xseq (k - 1) (r + 1)) :=
        Finset.sum_congr rfl fun r hr ↦ by
          rw [Finset.mem_range] at hr
          have hst1 : st (A (k - 1) + r) = k - 1 :=
            hst_unique (Nat.le_add_right _ _) (by rw [hA_succ]; omega)
          have hst2 : st (A (k - 1) + r + 1) = k - 1 :=
            hst_unique (by omega) (by rw [hA_succ]; omega)
          dsimp only [ξ]; rw [hst1, hst2, Nat.add_sub_cancel_left]; congr 2; omega
      rw [hcongr]
      have havg_prev := hNseq (k - 1) (stepLen (k - 1) (A (k - 1)) - 1) hlen_ge 0
      simp only [add_zero] at havg_prev
      have hden_pos : (0 : ℝ) < (stepLen (k - 1) (A (k - 1)) - 1 : ℕ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le (hN1 (k - 1)) hlen_ge)
      have hcast_k : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hsub
      have hstep_le : ((stepLen (k - 1) (A (k - 1)) - 1 : ℕ) : ℝ) ≤ Nat.cast (A k) := by
        exact_mod_cast (show stepLen (k - 1) (A (k - 1)) - 1 ≤ A k by omega)
      calc ∑ r ∈ Finset.range (stepLen (k - 1) (A (k - 1)) - 1),
              dist (T (xseq (k - 1) r)) (xseq (k - 1) (r + 1))
          ≤ 1 / (((k - 1 : ℕ) : ℝ) + 1) * ((stepLen (k - 1) (A (k - 1)) - 1 : ℕ) : ℝ) :=
            ((div_lt_iff₀ hden_pos).mp havg_prev).le
        _ ≤ 1 / (k : ℝ) * Nat.cast (A k) := by
            rw [hcast_k]; exact mul_le_mul_of_nonneg_left hstep_le (by positivity)
        _ = (Nat.cast (R := ℝ) (A k)) / (k : ℝ) := by ring
    have hsum_curr :
        ∑ i ∈ Finset.Ico (A k) m, dist (T (ξ i)) (ξ (i + 1)) ≤
          (Nseq k : ℝ) * D + (m : ℝ) / (k : ℝ) := by
      by_cases hshort : m - A k < Nseq k
      · calc ∑ i ∈ Finset.Ico (A k) m, dist (T (ξ i)) (ξ (i + 1))
            ≤ ∑ _i ∈ Finset.Ico (A k) m, D := Finset.sum_le_sum fun _ _ ↦ hbd _ _
          _ = ((m - A k : ℕ) : ℝ) * D := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ ≤ (Nseq k : ℝ) * D + (m : ℝ) / (k : ℝ) := le_trans
              (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hshort.le) hD)
              (le_add_of_nonneg_right (by positivity))
      · have hm_ge : Nseq k ≤ m - A k := not_lt.mp hshort
        have hm_pos' : 0 < m - A k := lt_of_lt_of_le (hN1 k) hm_ge
        rw [Finset.sum_Ico_eq_sum_range]
        have hcongr :
            ∑ r ∈ Finset.range (m - A k), dist (T (ξ (A k + r))) (ξ (A k + r + 1)) ≤
              (∑ r ∈ Finset.range (m - A k - 1), dist (T (xseq k r)) (xseq k (r + 1))) + D := by
          rw [show m - A k = (m - A k - 1) + 1 by omega, Finset.sum_range_succ]
          refine add_le_add (Finset.sum_congr rfl fun r hr ↦ ?_).le (hbd _ _)
          rw [Finset.mem_range] at hr
          have hk2' : m < A (k + 1) := hk2
          have hst1 : st (A k + r) = k :=
            hst_unique (Nat.le_add_right _ _) (lt_trans (by omega) hk2')
          have hst2 : st (A k + r + 1) = k :=
            hst_unique (by omega) (lt_trans (by omega) hk2')
          dsimp only [ξ]; rw [hst1, hst2, Nat.add_sub_cancel_left]; congr 2; omega
        have htail_le :
            ∑ r ∈ Finset.range (m - A k - 1), dist (T (xseq k r)) (xseq k (r + 1)) ≤
              ∑ r ∈ Finset.range (m - A k), dist (T (xseq k r)) (xseq k (r + 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ 1))
            fun _ _ _ ↦ dist_nonneg
        have havg_curr := hNseq k (m - A k) hm_ge 0; simp only [add_zero] at havg_curr
        have hmul := ((div_lt_iff₀ (Nat.cast_pos.mpr hm_pos' : (0 : ℝ) < (m - A k : ℕ))).mp
          havg_curr).le
        have hD_le : D ≤ (Nseq k : ℝ) * D := le_mul_of_one_le_left hD (by exact_mod_cast hN1 k)
        calc ∑ r ∈ Finset.range (m - A k), dist (T (ξ (A k + r))) (ξ (A k + r + 1))
            ≤ (1 / ((k : ℝ) + 1)) * ((m - A k : ℕ) : ℝ) + D :=
              hcongr.trans (add_le_add (htail_le.trans hmul) le_rfl)
          _ ≤ (1 / (k : ℝ)) * (m : ℝ) + (Nseq k : ℝ) * D :=
              add_le_add (mul_le_mul (one_div_le_one_div_of_le hk_real (by linarith))
                (by exact_mod_cast Nat.sub_le m (A k)) (by positivity) (by positivity)) hD_le
          _ = (Nseq k : ℝ) * D + (m : ℝ) / (k : ℝ) := by ring
    have hsplit : ∑ i ∈ Finset.range m, dist (T (ξ i)) (ξ (i + 1)) ≤
        (Nat.cast (R := ℝ) (A (k - 1)) + 1 + (Nseq k : ℝ)) * D +
          (Nat.cast (R := ℝ) (A k)) / (k : ℝ) + (m : ℝ) / (k : ℝ) := by
      have hAk_pos : 0 < A k := hA0 ▸ hA_strict hk_pos
      have hk1' : A k ≤ m := hk1
      have hAk1_le : A (k - 1) ≤ A k - 1 := by
        have := hA_strict (show k - 1 < k by omega); omega
      conv_lhs =>
        rw [← Finset.sum_range_add_sum_Ico _ hk1', ← Nat.sub_add_cancel hAk_pos,
          Finset.sum_range_succ, ← Finset.sum_range_add_sum_Ico _ hAk1_le]
      have hpre : ∑ i ∈ Finset.range (A (k - 1)), dist (T (ξ i)) (ξ (i + 1)) ≤
          Nat.cast (R := ℝ) (A (k - 1)) * D :=
        (Finset.sum_le_sum fun _ _ ↦ hbd _ _).trans_eq
          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
      have hcon1 : A k - 1 + 1 = A k := Nat.sub_add_cancel hAk_pos
      have hmid : dist (T (ξ (A k - 1))) (ξ (A k)) ≤ D := hbd _ _
      rw [show A k - Nat.succ 0 + Nat.succ 0 = A k from hcon1,
        show A k - Nat.succ 0 = A k - 1 from rfl]
      calc ∑ i ∈ Finset.range (A (k - 1)), dist (T (ξ i)) (ξ (i + 1)) +
              ∑ i ∈ Finset.Ico (A (k - 1)) (A k - 1), dist (T (ξ i)) (ξ (i + 1)) +
            dist (T (ξ (A k - 1))) (ξ (A k)) +
          ∑ i ∈ Finset.Ico (A k) m, dist (T (ξ i)) (ξ (i + 1))
          ≤ Nat.cast (R := ℝ) (A (k - 1)) * D + (Nat.cast (R := ℝ) (A k)) / (k : ℝ) + D +
              ((Nseq k : ℝ) * D + (m : ℝ) / (k : ℝ)) :=
            add_le_add (add_le_add (add_le_add hpre hsum_stage_prev) hmid) hsum_curr
        _ = (Nat.cast (R := ℝ) (A (k - 1)) + 1 + (Nseq k : ℝ)) * D +
              (Nat.cast (R := ℝ) (A k)) / (k : ℝ) + (m : ℝ) / (k : ℝ) := by ring
    have hD_term : (Nat.cast (R := ℝ) (A (k - 1)) + 1 + (Nseq k : ℝ)) * D ≤
        (Nat.cast (R := ℝ) (A k)) / (k : ℝ) := by
      have h1 : (Nat.cast (R := ℝ) (A (k - 1)) + 1 + (Nseq k : ℝ)) * D ≤
          ((A (k - 1) + Nseq k + 1 : ℕ) : ℝ) * ((Nat.ceil D + 1 : ℕ) : ℝ) := by
        push_cast; exact mul_le_mul (by linarith) (by linarith [Nat.le_ceil D]) hD (by positivity)
      have h2 : (k : ℝ) * ((A (k - 1) + Nseq k + 1 : ℕ) : ℝ) * ((Nat.ceil D + 1 : ℕ) : ℝ) ≤
          Nat.cast (A k) := by
        exact_mod_cast le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ k)))
          hAk_ge
      rw [le_div_iff₀ hk_real]
      calc (Nat.cast (R := ℝ) (A (k - 1)) + 1 + (Nseq k : ℝ)) * D * (k : ℝ)
          ≤ ((A (k - 1) + Nseq k + 1 : ℕ) : ℝ) * ((Nat.ceil D + 1 : ℕ) : ℝ) * (k : ℝ) :=
            mul_le_mul_of_nonneg_right h1 hk_real.le
        _ = (k : ℝ) * ((A (k - 1) + Nseq k + 1 : ℕ) : ℝ) * ((Nat.ceil D + 1 : ℕ) : ℝ) := by ring
        _ ≤ Nat.cast (A k) := h2
    have htotal : ∑ i ∈ Finset.range m, dist (T (ξ i)) (ξ (i + 1)) ≤ 3 * (m : ℝ) / (k : ℝ) := by
      have hAk_le : (Nat.cast (R := ℝ) (A k)) / (k : ℝ) ≤ (m : ℝ) / (k : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hk1) hk_real.le
      calc ∑ i ∈ Finset.range m, dist (T (ξ i)) (ξ (i + 1))
          ≤ (Nat.cast (R := ℝ) (A (k - 1)) + 1 + (Nseq k : ℝ)) * D +
              (Nat.cast (R := ℝ) (A k)) / (k : ℝ) + (m : ℝ) / (k : ℝ) := hsplit
        _ ≤ (m : ℝ) / (k : ℝ) + (m : ℝ) / (k : ℝ) + (m : ℝ) / (k : ℝ) :=
            add_le_add (add_le_add (hD_term.trans hAk_le) hAk_le) le_rfl
        _ = 3 * (m : ℝ) / (k : ℝ) := by ring
    have hk_lt : (1 : ℝ) / (k : ℝ) < η / 4 :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hk_ge)) hk₀
    calc (∑ i ∈ Finset.range m, dist (T (ξ i)) (ξ (i + 1))) / (m : ℝ)
        ≤ (3 * (m : ℝ) / (k : ℝ)) / (m : ℝ) := div_le_div_of_nonneg_right htotal hm_real.le
      _ = 3 * (1 / (k : ℝ)) := by field_simp [hm_real.ne']
      _ < η := by linarith
  obtain ⟨z₀, hz₀⟩ := h ξ hξ_aapo
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hz₀) (ε₀ / 2) (half_pos hε₀)
  obtain ⟨n, hn_ge, hn_lt, hn_sum⟩ :=
    (hcompact_stage K₀ (Lmin_of K₀ (A K₀))).choose_spec.2 (T^[A K₀] z₀)
  have h8Ak : 8 * A K₀ ≤ n := le_trans (le_max_left _ _) hn_ge
  have hn_pos : 0 < n := by
    have : Nseq K₀ + 1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn_ge)
    omega
  have hlt_K₀ := hK₀ (A K₀ + n) (le_trans (hA_strict.id_le K₀) (Nat.le_add_right _ _))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (avg_dist_nonneg _ _ _)] at hlt_K₀
  have hsum_ge : (5 * ε₀ / 8) * (n : ℝ) < ∑ i ∈ Finset.range (A K₀ + n), dist (T^[i] z₀) (ξ i) := by
    have hcongr : ∑ i ∈ Finset.Ico (A K₀) (A K₀ + n), dist (T^[i] z₀) (ξ i) =
        ∑ r ∈ Finset.range n, dist (T^[r] (T^[A K₀] z₀)) (xseq K₀ r) := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      refine Finset.sum_congr rfl fun r hr ↦ ?_; rw [Finset.mem_range] at hr
      have hst_r := hst_unique (Nat.le_add_right _ _)
        (by rw [hA_succ]; exact Nat.add_lt_add_left (lt_of_lt_of_le hr hn_lt) _)
      dsimp only [ξ]; rw [hst_r, Nat.add_sub_cancel_left, add_comm (A K₀) r,
        Function.iterate_add_apply]
    exact hn_sum.trans_le (hcongr.symm ▸ Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2) fun _ _ _ ↦ dist_nonneg)
  have hupper : ∑ i ∈ Finset.range (A K₀ + n), dist (T^[i] z₀) (ξ i) <
      (ε₀ / 2) * ((A K₀ + n : ℕ) : ℝ) :=
    (div_lt_iff₀ (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < (A K₀ + n : ℕ))).mp hlt_K₀
  have h89 : 8 * ((A K₀ + n : ℕ) : ℝ) ≤ 9 * (n : ℝ) := by
    exact_mod_cast (by omega : 8 * (A K₀ + n) ≤ 9 * n)
  nlinarith

private lemma exists_forall_ge_mem_of_add_closed {S : Set ℕ} (hne : S.Nonempty)
    (hpos : ∀ s ∈ S, 1 ≤ s) (hadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) :
    ∃ d ≥ 1, (∀ s ∈ S, d ∣ s) ∧ ∃ N : ℕ, ∀ k ≥ N, k * d ∈ S := by
  classical
  obtain ⟨m₀, hm₀⟩ := hne
  have hs_mul : ∀ {s} (_ : s ∈ S) (c : ℕ), 1 ≤ c → c * s ∈ S := fun {s} hs c hc ↦ by
    obtain ⟨t, rfl⟩ : ∃ t, c = t + 1 := ⟨c - 1, by omega⟩
    induction t with
    | zero => simpa using hs
    | succ t ih => rw [Nat.succ_mul]; exact hadd _ (ih (by omega)) _ hs
  have hex : ∃ d ≥ 1, ∃ N : ℕ, ∀ k ≥ N, k * d ∈ S := ⟨m₀, hpos m₀ hm₀, 1, hs_mul hm₀⟩
  let d : ℕ := Nat.find hex; have hd_spec := Nat.find_spec hex; have hd1 : 1 ≤ d := hd_spec.1
  obtain ⟨N, hN⟩ := hd_spec.2; refine ⟨d, hd1, fun s hs ↦ ?_, N, hN⟩; by_contra hndvd
  let g : ℕ := Nat.gcd s d; have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_right s hd1
  have hg_lt : g < d := lt_of_le_of_ne (Nat.gcd_le_right s hd1)
    fun heq ↦ hndvd (heq ▸ Nat.gcd_dvd_left s d)
  set x := Int.gcdA s d; set y := Int.gcdB s d
  let t : ℕ := Int.toNat (max (-x) y) + 1
  let a₀ : ℕ := Int.toNat (x + t * d); let q₀ : ℕ := Int.toNat (t * s - y)
  have ht_le : max (-x) y ≤ (Int.toNat (max (-x) y) : ℤ) := Int.self_le_toNat _
  have ht1 : -x + 1 ≤ (t : ℤ) := by dsimp only [t]; push_cast; linarith [le_max_left (-x) y]
  have ht2 : y + 1 ≤ (t : ℤ) := by dsimp only [t]; push_cast; linarith [le_max_right (-x) y]
  have hge : (1 : ℤ) ≤ x + (t : ℤ) * d := by
    have : (1 : ℤ) ≤ t := by dsimp only [t]; omega
    nlinarith [show (1 : ℤ) ≤ d by exact_mod_cast hd1]
  have hbez : a₀ * s = q₀ * d + g := by
    have hq_nn : (0 : ℤ) ≤ (t : ℤ) * s - y := by
      nlinarith [show (1 : ℤ) ≤ s by exact_mod_cast hpos s hs]
    zify; rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg hq_nn]
    linarith [show (g : ℤ) = (s : ℤ) * x + (d : ℤ) * y from Int.gcd_eq_gcd_ab s d]
  have ha₀ : 1 ≤ a₀ := by
    exact_mod_cast (show (1 : ℤ) ≤ a₀ by
      dsimp only [a₀]; rw [Int.toNat_of_nonneg (by omega)]; exact hge)
  refine Nat.find_min hex hg_lt ⟨hg1, d * (d * (q₀ + N + 1)), fun k hk ↦ ?_⟩
  let Q : ℕ := k / d; let R : ℕ := k % d
  have hQ_ge : d * (q₀ + N + 1) ≤ Q := (Nat.le_div_iff_mul_le hd1).mpr (by rw [mul_comm]; exact hk)
  have hR_lt : R < d := Nat.mod_lt k hd1
  have hle : R * q₀ + N ≤ Q * g := by
    have h1 : R * q₀ + N ≤ d * q₀ + N := by nlinarith
    have h2 : d * q₀ + N ≤ d * (q₀ + N + 1) := by nlinarith
    nlinarith
  have hk_eq : k * g = (Q * g - R * q₀) * d + (R * a₀) * s := by
    have hk_div : k = Q * d + R := by rw [mul_comm]; exact (Nat.div_add_mod k d).symm
    zify [show R * q₀ ≤ Q * g by omega]
    have hbez' : (a₀ : ℤ) * s = q₀ * d + g := by exact_mod_cast hbez
    have hk' : (k : ℤ) = Q * d + R := by exact_mod_cast hk_div
    calc (k : ℤ) * g = (Q * d + R) * g := by rw [hk']
      _ = (Q * g - R * q₀) * d + R * (q₀ * d + g) := by ring
      _ = (Q * g - R * q₀) * d + (R * a₀) * s := by rw [← hbez']; ring
  rw [hk_eq]
  rcases Nat.eq_zero_or_pos R with hR0 | hR
  · rw [hR0]; simp only [zero_mul, Nat.sub_zero, add_zero]; exact hN (Q * g) (by omega)
  · exact hadd _ (hN (Q * g - R * q₀) (by omega)) _ (hs_mul hs (R * a₀) (Nat.mul_pos hR ha₀))

private def twoBlock {X : Type*} (L : ℕ) (a b : ℕ → X) (j : ℕ) : X :=
  if (j / L) % 2 = 0 then a (j % L) else b (j % L)

private lemma twoBlock_apply_even {X : Type*} {L : ℕ} (hL : 1 ≤ L) (a b : ℕ → X)
    {s r : ℕ} (hr : r < L) : twoBlock L a b (s * (2 * L) + r) = a r := by
  have hdiv : (s * (2 * L) + r) / L = 2 * s := by
    rw [show s * (2 * L) + r = L * (2 * s) + r by ring, Nat.mul_add_div hL,
      Nat.div_eq_of_lt hr, add_zero]
  have hmod : (s * (2 * L) + r) % L = r := by
    rw [show s * (2 * L) + r = L * (2 * s) + r by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  simp only [twoBlock, hdiv, hmod, Nat.mul_mod_right, ↓reduceIte]

private lemma twoBlock_apply_odd {X : Type*} {L : ℕ} (hL : 1 ≤ L) (a b : ℕ → X)
    {s r : ℕ} (hr : r < L) : twoBlock L a b (s * (2 * L) + L + r) = b r := by
  have hdiv : (s * (2 * L) + L + r) / L = 2 * s + 1 := by
    rw [show s * (2 * L) + L + r = L * (2 * s + 1) + r by ring, Nat.mul_add_div hL,
      Nat.div_eq_of_lt hr, add_zero]
  have hmod : (s * (2 * L) + L + r) % L = r := by
    rw [show s * (2 * L) + L + r = L * (2 * s + 1) + r by ring, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hr]
  have hpar : (2 * s + 1) % 2 = 1 := by omega
  simp only [twoBlock, hdiv, hmod, hpar, one_ne_zero, ↓reduceIte]

private lemma isDeltaAvgPseudoOrbit_twoBlock {X : Type*} [PseudoMetricSpace X] [BoundedSpace X]
    {T : X → X} {L : ℕ} (hL : 1 ≤ L) {a b : ℕ → X}
    (ha : ∀ r, r + 1 < L → T (a r) = a (r + 1)) (hb : ∀ r, r + 1 < L → T (b r) = b (r + 1))
    {δ : ℝ} (hLδ : 3 * Metric.diam (Set.univ : Set X) < (L : ℝ) * δ) :
    IsDeltaAvgPseudoOrbit T δ (twoBlock L a b) := by
  classical
  let D : ℝ := Metric.diam (Set.univ : Set X); have hD : 0 ≤ D := Metric.diam_nonneg
  refine ⟨L, hL, fun n hn k ↦ ?_⟩
  let seams := (Finset.range n).filter (fun j ↦ (j + k) % L + 1 = L)
  have hseams_le : seams.card ≤ n / L + 2 := by
    rw [← Finset.card_range (n / L + 2)]
    refine Finset.card_le_card_of_injOn (fun j ↦ (j + k) / L - k / L) (fun j hj ↦ ?_)
      fun j₁ hj₁ j₂ hj₂ heq ↦ ?_
    · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj
      have hdiv_lt : (j + k) / L < n / L + k / L + 2 := by
        rw [Nat.div_lt_iff_lt_mul hL]
        have d1 := Nat.div_add_mod n L; have d2 := Nat.div_add_mod k L
        have m1 := Nat.mod_lt n hL; have m2 := Nat.mod_lt k hL; nlinarith
      have hdiv_ge : k / L ≤ (j + k) / L := Nat.div_le_div_right (by omega)
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by dsimp only; omega))
    · rw [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂
      have d1 := Nat.div_add_mod (j₁ + k) L; have d2 := Nat.div_add_mod (j₂ + k) L
      have hge : k / L ≤ (j₁ + k) / L ∧ k / L ≤ (j₂ + k) / L :=
        ⟨Nat.div_le_div_right (by omega), Nat.div_le_div_right (by omega)⟩
      dsimp only at heq
      have hdiv : (j₁ + k) / L = (j₂ + k) / L := by omega
      have hmod : (j₁ + k) % L = (j₂ + k) % L := by omega
      rw [hdiv, hmod] at d1; omega
  have h1 : 1 ≤ n / L := (Nat.le_div_iff_mul_le hL).mpr (by omega)
  have hratio : (seams.card : ℝ) / (n : ℝ) ≤ 3 / (L : ℝ) := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le hL hn)
    have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    have hseams_3 : (seams.card : ℝ) ≤ 3 * ((n / L : ℕ) : ℝ) := by exact_mod_cast (by omega)
    rw [div_le_div_iff₀ hn_pos hL_pos]
    calc (seams.card : ℝ) * (L : ℝ) ≤ (3 * ((n / L : ℕ) : ℝ)) * (L : ℝ) :=
          mul_le_mul_of_nonneg_right hseams_3 hL_pos.le
      _ = 3 * (((n / L : ℕ) : ℝ) * (L : ℝ)) := by ring
      _ ≤ 3 * (n : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.div_mul_le_self n L)
          (by norm_num)
  refine avg_dist_lt_of_bad_ratio (fun j ↦ T (twoBlock L a b (j + k)))
    (fun j ↦ twoBlock L a b (j + k + 1)) (lt_of_lt_of_le hL hn) seams hD le_rfl
    (fun j _ ↦ Metric.dist_le_diam_of_mem (Bornology.isBounded_univ.mpr inferInstance)
      (Set.mem_univ _) (Set.mem_univ _))
    (fun j hj hnot ↦ ?_) hratio (by
      rw [add_zero, div_mul_eq_mul_div, div_lt_iff₀ (Nat.cast_pos.mpr hL), mul_comm δ (L : ℝ)]
      exact hLδ)
  have hmod : (j + k) % L + 1 < L := lt_of_le_of_ne (Nat.mod_lt _ hL) fun heq ↦
    hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, heq⟩)
  have hdk : j + k = L * ((j + k) / L) + (j + k) % L := (Nat.div_add_mod (j + k) L).symm
  have hdiv1 : (j + k + 1) / L = (j + k) / L := by
    nth_rw 1 [hdk]; rw [add_assoc, Nat.mul_add_div hL, Nat.div_eq_of_lt hmod, add_zero]
  have hmod1 : (j + k + 1) % L = (j + k) % L + 1 := by
    nth_rw 1 [hdk]; rw [add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod]
  dsimp only [twoBlock]; rw [hdiv1, hmod1]
  split_ifs with hpar
  · rw [ha _ hmod, dist_self]
  · rw [hb _ hmod, dist_self]

private lemma not_limsup_avg_lt_of_block_lb {X : Type*} [PseudoMetricSpace X] [BoundedSpace X]
    {T : X → X} {c : ℕ → X} {L : ℕ} (hL : 1 ≤ L) {η₀ ε : ℝ} (hη₀ : 0 < η₀) (hε : ε < η₀ / 4)
    (z : X) (hz_lb : ∃ K : ℕ, ∀ s ≥ K, L * η₀ ≤
      ∑ r ∈ Finset.range (2 * L), dist (T^[s * (2 * L) + r] z) (c (s * (2 * L) + r))) :
    ¬ limsup (fun n : ℕ ↦ (∑ j ∈ Finset.range n, dist (T^[j] z) (c j)) / (n : ℝ))
      atTop < ε := by
  obtain ⟨K, hz_lb⟩ := hz_lb
  intro hlt
  have hfreq : ∃ᶠ n in atTop,
      η₀ / 4 ≤ (∑ j ∈ Finset.range n, dist (T^[j] z) (c j)) / (n : ℝ) := by
    rw [Filter.frequently_atTop]; intro N₀
    let M : ℕ := max K (max N₀ 1)
    have hM_pos : 0 < M :=
      lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _))
    refine ⟨(K + M) * (2 * L), by nlinarith [show N₀ ≤ M by omega], ?_⟩
    have hsum : (M : ℝ) * ((L : ℝ) * η₀) ≤
        ∑ j ∈ Finset.range ((K + M) * (2 * L)), dist (T^[j] z) (c j) := by
      have hsub_ge : ∑ s ∈ Finset.Ico K (K + M),
          ∑ r ∈ Finset.range (2 * L), dist (T^[s * (2 * L) + r] z) (c (s * (2 * L) + r)) ≤
          ∑ j ∈ Finset.range ((K + M) * (2 * L)), dist (T^[j] z) (c j) := by
        have hind : ∀ t : ℕ, ∑ s ∈ Finset.Ico K (K + t),
            ∑ r ∈ Finset.range (2 * L), dist (T^[s * (2 * L) + r] z) (c (s * (2 * L) + r)) =
            ∑ j ∈ Finset.Ico (K * (2 * L)) ((K + t) * (2 * L)), dist (T^[j] z) (c j) := by
          intro t; induction t with
          | zero => simp
          | succ t iht =>
            rw [show K + (t + 1) = (K + t) + 1 by omega, Finset.sum_Ico_succ_top (by omega), iht]
            have hadd : (K + t + 1) * (2 * L) = (K + t) * (2 * L) + 2 * L := by ring
            have hcon := Finset.sum_Ico_consecutive
              (f := fun j ↦ dist (T^[j] z) (c j))
              (show K * (2 * L) ≤ (K + t) * (2 * L) by nlinarith) (Nat.le_add_right _ (2 * L))
            rw [hadd, ← hcon]; congr 1
            rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
        rw [hind M]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) fun _ _ _ ↦ dist_nonneg
      calc (M : ℝ) * ((L : ℝ) * η₀)
          = ∑ _s ∈ Finset.Ico K (K + M), (L : ℝ) * η₀ := by
            rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
        _ ≤ ∑ s ∈ Finset.Ico K (K + M),
              ∑ r ∈ Finset.range (2 * L), dist (T^[s * (2 * L) + r] z) (c (s * (2 * L) + r)) :=
            Finset.sum_le_sum fun s hs ↦ hz_lb s (Finset.mem_Ico.mp hs).1
        _ ≤ ∑ j ∈ Finset.range ((K + M) * (2 * L)), dist (T^[j] z) (c j) := hsub_ge
    rw [le_div_iff₀ (Nat.cast_pos.mpr (by positivity))]
    have hKM : (K + M : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (by omega : K + M ≤ 2 * M)
    have hLη : (0 : ℝ) ≤ (L : ℝ) * η₀ := by positivity
    have h4 : η₀ / 4 * (((K + M) * (2 * L) : ℕ) : ℝ) ≤ (M : ℝ) * ((L : ℝ) * η₀) := by
      push_cast; nlinarith
    exact h4.trans hsum
  exact absurd hlt (not_lt_of_ge ((le_limsup_of_frequently_le hfreq
    (avg_dist_isBoundedUnder _ _)).trans' hε.le))

private lemma sum_range_two_mul_ge_of_even {f : ℕ → ℝ} (hf : ∀ r, 0 ≤ f r) {L : ℕ} {c : ℝ}
    (h : ∀ r < L, c ≤ f r) : (L : ℝ) * c ≤ ∑ r ∈ Finset.range (2 * L), f r := by
  rw [two_mul, Finset.sum_range_add]
  calc (L : ℝ) * c = ∑ _r ∈ Finset.range L, c := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ r ∈ Finset.range L, f r := Finset.sum_le_sum fun r hr ↦ h r (Finset.mem_range.mp hr)
    _ ≤ _ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ hf _)

private lemma sum_range_two_mul_ge_of_odd {f : ℕ → ℝ} (hf : ∀ r, 0 ≤ f r) {L : ℕ} {c : ℝ}
    (h : ∀ r < L, c ≤ f (L + r)) : (L : ℝ) * c ≤ ∑ r ∈ Finset.range (2 * L), f r := by
  rw [two_mul, Finset.sum_range_add]
  calc (L : ℝ) * c = ∑ _r ∈ Finset.range L, c := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ r ∈ Finset.range L, f (L + r) := Finset.sum_le_sum fun r hr ↦ h r (Finset.mem_range.mp hr)
    _ ≤ _ := le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ hf _)

/-- On a compact metric space, average shadowing implies chain mixing for every continuous
surjection. -/
theorem HasAvgShadowing.isChainMixing {X : Type*} [MetricSpace X] [CompactSpace X] {T : X → X}
    (hT : Continuous T) (hsurj : Function.Surjective T) (h : HasAvgShadowing T) :
    IsChainMixing T := by
  classical
  by_cases hsub : Subsingleton X
  · exact fun δ hδ ↦ ⟨1, le_rfl, fun x y n _ ↦ ⟨fun _ ↦ x, rfl, Subsingleton.elim x y,
      fun _ _ ↦ by rw [Subsingleton.elim (T x) x, dist_self]; exact hδ.le⟩⟩
  intro δ hδ
  let D : ℝ := Metric.diam (Set.univ : Set X); have hD : 0 ≤ D := Metric.diam_nonneg
  have hstep_A : ∀ x y : X, ∃ m ≥ 1, ∃ z : ℕ → X,
      z 0 = x ∧ z m = y ∧ IsFiniteDeltaChain T (δ / 2) m z := by
    intro x y
    let U : Set X := {w : X | ∃ m ≥ 1, ∃ z : ℕ → X,
      z 0 = x ∧ z m = w ∧ IsFiniteDeltaChain T (δ / 2) m z}
    by_contra hy_not
    have hU_closed : ∀ u ∈ U, T u ∈ U := fun u ⟨m, hm, z, hz0, hzm, hz⟩ ↦
      ⟨m + 1, by omega, fun k ↦ if k ≤ m then z k else T u, by simp [hz0], by simp,
        IsFiniteDeltaChain.snoc hz (by rw [hzm, dist_self]; exact (half_pos hδ).le)⟩
    have hsep : ∀ u ∈ U, ∀ v ∉ U, δ / 2 < dist (T u) v := by
      intro u ⟨m, hm, z, hz0, hzm, hz⟩ v hv; by_contra! hle
      exact hv ⟨m + 1, by omega, fun k ↦ if k ≤ m then z k else v, by simp [hz0], by simp,
        IsFiniteDeltaChain.snoc hz (hzm.symm ▸ hle)⟩
    have hTx : T x ∈ U := ⟨1, le_rfl, fun k ↦ if k = 0 then x else T x, rfl, rfl,
      fun k hk ↦ by rcases Nat.lt_one_iff.mp hk with rfl; simp [(half_pos hδ).le]⟩
    choose pre hpre using hsurj
    let yback : ℕ → X := fun k ↦ Nat.rec y (fun _ cur ↦ pre cur) k
    have hyback_step : ∀ k, T (yback (k + 1)) = yback k := fun k ↦ hpre (yback k)
    have hyback_not : ∀ k, yback k ∉ U := fun k ↦ by
      induction k with
      | zero => exact hy_not
      | succ k ih => intro hmem; exact ih (hyback_step k ▸ hU_closed _ hmem)
    obtain ⟨δ₀, hδ₀, hsh⟩ := h (δ / 9) (by positivity)
    obtain ⟨L₀, hL₀⟩ := exists_nat_gt (3 * D / δ₀)
    let L : ℕ := L₀ + 1; have hL : 1 ≤ L := by omega
    let a : ℕ → X := fun r ↦ T^[r + 2] x
    let b : ℕ → X := fun r ↦ yback (L - 1 - r)
    have ha_step : ∀ r, r + 1 < L → T (a r) = a (r + 1) := fun r _ ↦ by
      dsimp only [a]; rw [← Function.iterate_succ_apply' T (r + 2) x]
    have hb_step : ∀ r, r + 1 < L → T (b r) = b (r + 1) := fun r hr ↦ by
      dsimp only [b]; rw [show L - 1 - r = (L - 1 - (r + 1)) + 1 by omega]; exact hyback_step _
    have hLδ : 3 * D < (L : ℝ) * δ₀ :=
      (div_lt_iff₀ hδ₀).mp (hL₀.trans ((Nat.cast_lt (α := ℝ)).mpr (Nat.lt_succ_self L₀)))
    obtain ⟨z, _hz_bdd, hz⟩ :=
      hsh (twoBlock L a b) (isDeltaAvgPseudoOrbit_twoBlock hL ha_step hb_step hLδ)
    refine not_limsup_avg_lt_of_block_lb (T := T) (c := twoBlock L a b) hL (half_pos hδ)
      (by linarith) z ?_ hz
    by_cases hex : ∃ j₀ : ℕ, T^[j₀] z ∈ U
    · obtain ⟨j₀, hj₀⟩ := hex
      have hU_ge : ∀ j ≥ j₀, T^[j] z ∈ U := fun j hj ↦ by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj; clear hj
        induction d with
        | zero => simpa using hj₀
        | succ d ih => rw [← add_assoc, Function.iterate_succ_apply']; exact hU_closed _ ih
      refine ⟨j₀ + 1, fun s hs ↦ sum_range_two_mul_ge_of_odd (fun _ ↦ dist_nonneg) fun r hr ↦ ?_⟩
      have hidx : s * (2 * L) + (L + r) = (s * (2 * L) + (L + r) - 1) + 1 := by omega
      have h1 : T^[s * (2 * L) + (L + r)] z = T (T^[s * (2 * L) + (L + r) - 1] z) := by
        nth_rw 1 [hidx]; rw [Function.iterate_succ_apply']
      rw [← add_assoc, twoBlock_apply_odd hL a b hr, add_assoc, h1]
      exact (hsep _ (hU_ge _ (by nlinarith)) _ (hyback_not _)).le
    · push Not at hex
      have hTr : ∀ r : ℕ, T^[r] (T x) ∈ U := fun r ↦ by
        induction r with
        | zero => exact hTx
        | succ r ihr => rw [Function.iterate_succ_apply']; exact hU_closed _ ihr
      refine ⟨0, fun s _ ↦ sum_range_two_mul_ge_of_even (fun _ ↦ dist_nonneg) fun r hr ↦ ?_⟩
      rw [twoBlock_apply_even hL a b hr]
      have haU : a r = T (T^[r] (T x)) := by
        dsimp only [a]; rw [Function.iterate_succ_apply' T (r + 1) x, Function.iterate_succ_apply]
      rw [haU, dist_comm]; exact (hsep _ (hTr r) _ (hex _)).le
  obtain ⟨x₀⟩ : Nonempty X := (not_subsingleton_iff_nontrivial.mp hsub).to_nonempty
  let S : Set ℕ := {m : ℕ | 1 ≤ m ∧ ∃ z : ℕ → X,
    z 0 = x₀ ∧ z m = x₀ ∧ IsFiniteDeltaChain T (δ / 2) m z}
  obtain ⟨p, hp1, hp_dvd, N₀, hN₀⟩ := exists_forall_ge_mem_of_add_closed (S := S)
    (hstep_A x₀ x₀) (fun _ hm ↦ hm.1) fun a ⟨ha1, z₁, hz₁0, hz₁a, hz₁c⟩
      b ⟨hb1, z₂, hz₂0, hz₂b, hz₂c⟩ ↦
      let hap := hz₁c.append hz₂c (hz₁a.trans hz₂0.symm)
      ⟨by omega, fun k ↦ if k ≤ a then z₁ k else z₂ (k - a),
        hap.1.trans hz₁0, hap.2.1.trans hz₂b, hap.2.2⟩
  have hp_one : p = 1 := by
    by_contra hp_ne; have hp2 : 2 ≤ p := by omega
    let C : ℕ → Set X := fun k ↦ {w : X | ∃ m ≥ 1, m % p = k % p ∧ ∃ z : ℕ → X,
      z 0 = x₀ ∧ z m = w ∧ IsFiniteDeltaChain T (δ / 2) m z}
    have hC_succ : ∀ k w, w ∈ C k → T w ∈ C (k + 1) := fun k w ⟨m, hm, hmod, z, hz0, hzm, hz⟩ ↦
      ⟨m + 1, by omega, by rw [Nat.add_mod, hmod, ← Nat.add_mod],
        fun i ↦ if i ≤ m then z i else T w, by simp [hz0], by simp,
        IsFiniteDeltaChain.snoc hz (by rw [hzm, dist_self]; exact (half_pos hδ).le)⟩
    have hC_iter : ∀ k j w, w ∈ C k → T^[j] w ∈ C (k + j) := fun k j w hw ↦ by
      induction j with
      | zero => simpa using hw
      | succ j ih => rw [Function.iterate_succ_apply', ← add_assoc]; exact hC_succ _ _ ih
    have hC_disj : ∀ {k₁ k₂ w}, w ∈ C k₁ → w ∈ C k₂ → k₁ % p = k₂ % p := by
      rintro k₁ k₂ w ⟨m₁, hm₁, hmod₁, z₁, hz₁0, hz₁w, hz₁⟩ ⟨m₂, hm₂, hmod₂, z₂, hz₂0, hz₂w, hz₂⟩
      obtain ⟨m', hm', z', hz'0, hz'x, hz'⟩ := hstep_A w x₀
      have ha1 := hz₁.append hz' (hz₁w.trans hz'0.symm)
      have ha2 := hz₂.append hz' (hz₂w.trans hz'0.symm)
      have hd1 : (m₁ + m') % p = 0 := Nat.mod_eq_zero_of_dvd (hp_dvd _
        ⟨by omega, fun i ↦ if i ≤ m₁ then z₁ i else z' (i - m₁),
          ha1.1.trans hz₁0, ha1.2.1.trans hz'x, ha1.2.2⟩)
      have hd2 : (m₂ + m') % p = 0 := Nat.mod_eq_zero_of_dvd (hp_dvd _
        ⟨by omega, fun i ↦ if i ≤ m₂ then z₂ i else z' (i - m₂),
          ha2.1.trans hz₂0, ha2.2.1.trans hz'x, ha2.2.2⟩)
      have hmod_eq : Nat.ModEq p (k₁ + m') (k₂ + m') := by
        change (k₁ + m') % p = (k₂ + m') % p
        rw [Nat.add_mod, ← hmod₁, ← Nat.add_mod, hd1, Nat.add_mod, ← hmod₂, ← Nat.add_mod, hd2]
      exact Nat.ModEq.add_right_cancel' m' hmod_eq
    have hC_ball : ∀ k y, y ∈ C k → ∀ v, dist y v < δ / 2 → v ∈ C k := by
      intro k y hy v hyv; obtain ⟨w, hTw⟩ := hsurj y
      obtain ⟨m_w, hm_w, z_w, hz_w0, hz_ww, hz_w⟩ := hstep_A x₀ w
      have hmod_eq : (m_w + 1) % p = k % p :=
        hC_disj (hTw ▸ hC_succ m_w w ⟨m_w, hm_w, rfl, z_w, hz_w0, hz_ww, hz_w⟩) hy
      exact ⟨m_w + 1, by omega, hmod_eq, fun i ↦ if i ≤ m_w then z_w i else v,
        by simp [hz_w0], by simp,
        IsFiniteDeltaChain.snoc hz_w (by rw [hz_ww, hTw]; exact hyv.le)⟩
    have hx₀C : x₀ ∈ C 0 := by
      obtain ⟨m, hm1, z, hz0, hzx, hz⟩ := hstep_A x₀ x₀
      exact ⟨m, hm1, Nat.mod_eq_zero_of_dvd (hp_dvd m ⟨hm1, z, hz0, hzx, hz⟩), z, hz0, hzx, hz⟩
    have hTx₀C : T x₀ ∈ C 1 := hC_succ 0 x₀ hx₀C
    obtain ⟨δ₀, hδ₀, hsh⟩ := h (δ / 9) (by positivity)
    obtain ⟨q₀, hq₀⟩ := exists_nat_gt (3 * D / (p * δ₀))
    let q : ℕ := q₀ + 1; let L : ℕ := p * q
    have hL : 1 ≤ L := Nat.mul_pos hp1 (by omega)
    have hLδ : 3 * D < (L : ℝ) * δ₀ := by
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp1
      have h1 : 3 * D / ((p : ℝ) * δ₀) < (q : ℝ) :=
        hq₀.trans ((Nat.cast_lt (α := ℝ)).mpr (Nat.lt_succ_self q₀))
      have h2 := (div_lt_iff₀ (mul_pos hp_pos hδ₀)).mp h1
      dsimp only [L]; push_cast; linarith
    let a : ℕ → X := fun r ↦ T^[r] x₀; let b : ℕ → X := fun r ↦ T^[r] (T x₀)
    obtain ⟨z, _hz_bdd, hz⟩ := hsh (twoBlock L a b) (isDeltaAvgPseudoOrbit_twoBlock hL
      (fun r _ ↦ (Function.iterate_succ_apply' T r x₀).symm)
      (fun r _ ↦ (Function.iterate_succ_apply' T r (T x₀)).symm) hLδ)
    obtain ⟨m_z, hm_z, z_z, hz_z0, hz_zz, hz_z⟩ := hstep_A x₀ z
    have hzC : z ∈ C m_z := ⟨m_z, hm_z, rfl, z_z, hz_z0, hz_zz, hz_z⟩
    refine not_limsup_avg_lt_of_block_lb (T := T) (c := twoBlock L a b) hL (half_pos hδ)
      (by linarith) z ⟨0, fun s _ ↦ ?_⟩ hz
    by_cases hm_mod : m_z % p = 0
    · refine sum_range_two_mul_ge_of_odd (fun _ ↦ dist_nonneg) fun r hr ↦ ?_
      rw [← add_assoc, twoBlock_apply_odd hL a b hr, add_assoc]
      by_contra! hlt
      have hdisj := hC_disj (hC_iter m_z (s * (2 * L) + (L + r)) z hzC)
        (hC_ball _ _ (hC_iter 1 r (T x₀) hTx₀C) _ (by rwa [dist_comm]))
      have hdvd_L : (s * (2 * L) + (L + r)) % p = r % p := by
        dsimp only [L]
        rw [show s * (2 * (p * q)) + (p * q + r) = p * (s * (2 * q) + q) + r by ring,
          Nat.mul_add_mod]
      have h1 : (m_z + (s * (2 * L) + (L + r))) % p = r % p := by
        rw [Nat.add_mod, hm_mod, hdvd_L, zero_add, Nat.mod_mod]
      have h2 : Nat.ModEq p (0 + r) (1 + r) := by
        change (0 + r) % p = (1 + r) % p; rw [zero_add, ← h1]; exact hdisj
      have h01 : 0 % p = 1 % p := Nat.ModEq.add_right_cancel' r h2
      rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at h01; omega
    · refine sum_range_two_mul_ge_of_even (fun _ ↦ dist_nonneg) fun r hr ↦ ?_
      rw [twoBlock_apply_even hL a b hr]
      by_contra! hlt
      have hdisj := hC_disj (hC_iter m_z (s * (2 * L) + r) z hzC)
        (hC_ball _ _ (hC_iter 0 r x₀ hx₀C) _ (by rwa [dist_comm]))
      have hdvd_L : (s * (2 * L) + r) % p = r % p := by
        dsimp only [L]
        rw [show s * (2 * (p * q)) + r = p * (s * (2 * q)) + r by ring, Nat.mul_add_mod]
      have h1 : (m_z + (s * (2 * L) + r)) % p = (m_z + r) % p := by
        rw [Nat.add_mod, hdvd_L, ← Nat.add_mod]
      have h2 : Nat.ModEq p (m_z + r) (0 + r) := by
        change (m_z + r) % p = (0 + r) % p; rw [← h1]; exact hdisj
      have hm0 : m_z % p = 0 % p := Nat.ModEq.add_right_cancel' r h2
      exact hm_mod (by simpa using hm0)
  have hloop : ∀ k ≥ max N₀ 1, ∃ z : ℕ → X,
      z 0 = x₀ ∧ z k = x₀ ∧ IsFiniteDeltaChain T (δ / 2) k z := fun k hk ↦ by
    have hk' := hN₀ k (le_trans (le_max_left _ _) hk); rw [hp_one, mul_one] at hk'; exact hk'.2
  obtain ⟨S₁, hS₁⟩ := isCompact_univ.elim_finite_subcover
    (fun c : X ↦ T ⁻¹' Metric.ball (T c) (δ / 2)) (fun c ↦ Metric.isOpen_ball.preimage hT)
    fun u _ ↦ Set.mem_iUnion.mpr ⟨u, Metric.mem_ball_self (half_pos hδ)⟩
  obtain ⟨S₂, hS₂⟩ := isCompact_univ.elim_finite_subcover (fun d : X ↦ Metric.ball d (δ / 2))
    (fun _ ↦ Metric.isOpen_ball)
    fun v _ ↦ Set.mem_iUnion.mpr ⟨v, Metric.mem_ball_self (half_pos hδ)⟩
  choose mc hmc1 hmc using fun c : X ↦ hstep_A c x₀
  choose md hmd1 hmd using fun d : X ↦ hstep_A x₀ d
  let M : ℕ := S₁.sup mc + max N₀ 1 + S₂.sup md
  refine ⟨M, by omega, fun u v n hn ↦ ?_⟩
  obtain ⟨c, hcS, huc⟩ := Set.mem_iUnion₂.mp (hS₁ (Set.mem_univ u))
  obtain ⟨d, hdS, hdv⟩ := Set.mem_iUnion₂.mp (hS₂ (Set.mem_univ v))
  have hle1 : mc c ≤ S₁.sup mc := Finset.le_sup hcS
  have hle2 : md d ≤ S₂.sup md := Finset.le_sup hdS
  let mMid : ℕ := n - mc c - md d
  have hmMid : max N₀ 1 ≤ mMid := by omega
  obtain ⟨zc, hzc0, hzcx, hzcc⟩ := hmc c
  obtain ⟨zm, hzm0, hzmx, hzmc⟩ := hloop mMid hmMid
  obtain ⟨zd, hzd0, hzdd, hzdc⟩ := hmd d
  let z₁ := fun k ↦ if k ≤ mc c then zc k else zm (k - mc c)
  have hz₁ := hzcc.append hzmc (hzcx.trans hzm0.symm)
  let z := fun k ↦ if k ≤ mc c + mMid then z₁ k else zd (k - (mc c + mMid))
  have hz := hz₁.2.2.append hzdc (hz₁.2.1.trans (hzmx.trans hzd0.symm))
  have hzn : mc c + mMid + md d = n := by omega
  let z' : ℕ → X := fun k ↦ if k = 0 then u else if k = n then v else z k
  refine ⟨z', rfl, by simp [z', show n ≠ 0 by omega], fun k hk ↦ ?_⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · have := hmc1 c; have := hmd1 d
    simp only [z', ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ n by omega]
    have hstep0 : dist (T (z 0)) (z 1) ≤ δ / 2 := hz.2.2 0 (by omega)
    have h0 : z 0 = c := by simp [z, z₁, hzc0]
    rw [h0] at hstep0
    have huc' : dist (T u) (T c) < δ / 2 := by simpa [Metric.mem_ball] using huc
    linarith [dist_triangle (T u) (T c) (z 1)]
  · rcases eq_or_ne (k + 1) n with hk1 | hk1
    · have hkn : k ≠ n := by omega
      simp only [z', hk0, ↓reduceIte, hkn, hk1, show n ≠ 0 by omega]
      have hstepn : dist (T (z k)) (z (k + 1)) ≤ δ / 2 := hz.2.2 k (by omega)
      have hzend : z (mc c + mMid + md d) = d := hz.2.1.trans hzdd
      rw [show k + 1 = mc c + mMid + md d by omega, hzend] at hstepn
      have hdv' : dist d v < δ / 2 := by simpa [Metric.mem_ball, dist_comm] using hdv
      linarith [dist_triangle (T (z k)) d v]
    · have hkn : k ≠ n := by omega
      simp only [z', hk0, ↓reduceIte, hkn, hk1]
      exact (hz.2.2 k (by omega)).trans (by linarith)

/-- On a compact metric space, asymptotic average shadowing implies chain mixing for every
continuous surjection. -/
theorem HasAsymptoticAvgShadowing.isChainMixing {X : Type*} [MetricSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) (hsurj : Function.Surjective T)
    (h : HasAsymptoticAvgShadowing T) : IsChainMixing T :=
  HasAvgShadowing.isChainMixing hT hsurj (HasAsymptoticAvgShadowing.hasAvgShadowing hT h)

end AASPtoASPandChainMixing

/-! ### Besicovitch completeness and Can–Trilles Theorem 4.5 (`[CT, Thm. 4.5]`) -/

section BesicovitchCompleteness

/-- A dynamical system `(X, T)` is Besicovitch complete if every `orbitBesicovitchDist T`-Cauchy
sequence in `X` converges in `orbitBesicovitchDist T` to some point `z : X`. -/
def IsBesicovitchComplete {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∀ u : ℕ → X,
    (∀ ε > 0, ∃ K : ℕ, ∀ p ≥ K, ∀ q ≥ K, orbitBesicovitchDist T (u p) (u q) < ε) →
    ∃ z : X, Tendsto (fun k : ℕ ↦ orbitBesicovitchDist T (u k) z) atTop (𝓝 0)

lemma isBesicovitchComplete_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    IsBesicovitchComplete T =
      (∀ u : ℕ → X,
        (∀ ε > 0, ∃ K : ℕ, ∀ p ≥ K, ∀ q ≥ K, orbitBesicovitchDist T (u p) (u q) < ε) →
        ∃ z : X, Tendsto (fun k : ℕ ↦ orbitBesicovitchDist T (u k) z) atTop (𝓝 0)) := rfl

@[simp, grind =]
lemma isBesicovitchComplete_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsBesicovitchComplete T ↔
      ∀ u : ℕ → X,
        (∀ ε > 0, ∃ K : ℕ, ∀ p ≥ K, ∀ q ≥ K, orbitBesicovitchDist T (u p) (u q) < ε) →
        ∃ z : X, Tendsto (fun k : ℕ ↦ orbitBesicovitchDist T (u k) z) atTop (𝓝 0) := Iff.rfl

/-- Asymptotic average shadowing implies Besicovitch completeness on every bounded pseudometric
space. -/
theorem HasAsymptoticAvgShadowing.isBesicovitchComplete {X : Type*} [PseudoMetricSpace X]
    [BoundedSpace X] {T : X → X} (h : HasAsymptoticAvgShadowing T) :
    IsBesicovitchComplete T := by
  classical
  intro u hu
  let D : ℝ := Metric.diam (Set.univ : Set X); have hD : 0 ≤ D := Metric.diam_nonneg
  have hbd : ∀ a b : X, dist a b ≤ D := fun a b ↦
    Metric.dist_le_diam_of_mem (Bornology.isBounded_univ.mpr inferInstance)
      (Set.mem_univ a) (Set.mem_univ b)
  choose K hK using fun m : ℕ ↦ hu ((1 / 2 : ℝ) ^ (m + 2)) (by positivity)
  let φ : ℕ → ℕ := fun m ↦ Nat.rec (K 0) (fun k prev ↦ max (prev + 1) (K (k + 1))) m
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
    change φ k < max (φ k + 1) (K (k + 1)); omega
  have hKφ : ∀ m, K m ≤ φ m := fun m ↦ by
    cases m with | zero => exact le_rfl | succ k => exact le_max_right _ _
  let y : ℕ → X := fun m ↦ u (φ m)
  have hy_dist : ∀ m, orbitBesicovitchDist T (y m) (y (m + 1)) < (1 / 2 : ℝ) ^ (m + 2) := fun m ↦
    hK m (φ m) (hKφ m) (φ (m + 1)) (le_trans (hKφ m) (hφ_strict (Nat.lt_succ_self m)).le)
  have hLex : ∀ m : ℕ, ∃ L ≥ 1, ∀ n ≥ L,
      (∑ j ∈ Finset.range n, dist (T^[j] (y m)) (T^[j] (y (m + 1)))) / (n : ℝ) <
        (1 / 2 : ℝ) ^ (m + 2) := fun m ↦ by
    have hm := hy_dist m; rw [orbitBesicovitchDist_def, besicovitchDist_def] at hm
    obtain ⟨L, hL⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hm
      (avg_dist_isBoundedUnder _ _))
    exact ⟨max L 1, le_max_right _ _, fun n hn ↦ hL n (le_trans (le_max_left _ _) hn)⟩
  choose L hL1 hL using hLex
  let M : ℕ → ℕ := fun m ↦ Nat.rec 0 (fun k prev ↦ max (L k) (prev + 1) + (k + 2) * (prev + 1)) m
  have hM0 : M 0 = 0 := rfl
  have hM_succ : ∀ k, M (k + 1) = max (L k) (M k + 1) + (k + 2) * (M k + 1) := fun _ ↦ rfl
  have hM_strict : StrictMono M := strictMono_nat_of_lt_succ fun k ↦ by
    rw [hM_succ]; have : M k + 1 ≤ max (L k) (M k + 1) := le_max_right _ _; omega
  have hLM : ∀ s, L s ≤ M (s + 1) := fun s ↦ by
    rw [hM_succ]; exact le_trans (le_max_left _ _) (Nat.le_add_right _ _)
  have hM_growth : ∀ k, (k + 2) * (M k + 1) ≤ M (k + 1) := fun k ↦ by
    rw [hM_succ]; exact Nat.le_add_left _ _
  let st : ℕ → ℕ := fun j ↦ (stage_mem_find hM0 hM_strict j).choose
  have hst : ∀ j, M (st j) ≤ j ∧ j < M (st j + 1) :=
    fun j ↦ (stage_mem_find hM0 hM_strict j).choose_spec
  have hst_unique : ∀ {j m : ℕ}, M m ≤ j → j < M (m + 1) → st j = m :=
    fun hm1 hm2 ↦ stage_unique hM_strict (hst _) ⟨hm1, hm2⟩
  let η : ℕ → X := fun j ↦ T^[j] (y (st j))
  have hη_aapo : IsAsymptoticAvgPseudoOrbit T η := by
    rw [isAsymptoticAvgPseudoOrbit_iff, Metric.tendsto_atTop]; intro ε hε
    obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt (show 0 < ε / (3 * (D + 1)) by positivity)
    refine ⟨M (m₀ + 1), fun n hn ↦ ?_⟩
    have hn_pos : 0 < n := lt_of_lt_of_le (hM0 ▸ hM_strict (Nat.succ_pos m₀)) hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (avg_dist_nonneg _ _ n)]
    obtain ⟨m, hm1, hm2⟩ := stage_mem_find hM0 hM_strict n
    have hm_ge : m₀ + 1 ≤ m := by
      by_contra! hlt
      exact absurd (lt_of_le_of_lt hn (lt_of_lt_of_le hm2 (hM_strict.monotone hlt))) (lt_irrefl _)
    have hm_pos : 0 < m := by omega
    let bad : Finset ℕ := Finset.range (M (m - 1)) ∪ {M m - 1, n - 1}
    have hbad_card : bad.card ≤ M (m - 1) + 2 :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add (by rw [Finset.card_range])
        (Finset.card_le_two))
    have hprev_le : (m + 1) * (M (m - 1) + 1) ≤ n := by
      have hg := hM_growth (m - 1)
      rw [show m - 1 + 2 = m + 1 by omega, Nat.sub_add_cancel hm_pos] at hg
      exact le_trans hg hm1
    have hm_le_n : m ≤ n := le_trans (hM_strict.id_le m) hm1
    have hratio : (bad.card : ℝ) / (n : ℝ) ≤ 3 / (m : ℝ) := by
      have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
      have hbad3 : (bad.card : ℝ) * (m : ℝ) ≤ 3 * (n : ℝ) := by
        have : bad.card * m ≤ 3 * n := by nlinarith
        exact_mod_cast this
      rwa [div_le_div_iff₀ hn_real hm_real]
    refine avg_dist_lt_of_bad_ratio (fun j ↦ T (η j)) (fun j ↦ η (j + 1)) hn_pos bad hD le_rfl
      (fun j _ ↦ hbd _ _) (fun j hj hnot ↦ ?_) hratio ?_
    · have hj1 : M (m - 1) ≤ j := by
        by_contra! hlt; exact hnot (Finset.mem_union_left _ (Finset.mem_range.mpr hlt))
      have hne1 : j ≠ M m - 1 := fun heq ↦
        hnot (Finset.mem_union_right _ (heq ▸ Finset.mem_insert_self _ _))
      have hne2 : j ≠ n - 1 := fun heq ↦
        hnot (Finset.mem_union_right _
          (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      have hst_eq : st (j + 1) = st j := by
        rcases lt_or_ge j (M m) with hlt | hge
        · have h1 := hst_unique hj1 (by rw [Nat.sub_add_cancel hm_pos]; exact hlt)
          have h2 := hst_unique (by omega : M (m - 1) ≤ j + 1)
            (by rw [Nat.sub_add_cancel hm_pos]; omega)
          exact h2.trans h1.symm
        · exact (hst_unique (by omega) (lt_of_lt_of_le (by omega : j + 1 < n) hm2.le)).trans
            (hst_unique hge (lt_trans hj hm2)).symm
      dsimp only [η]; rw [hst_eq, ← Function.iterate_succ_apply' T j, dist_self]
    · have hm_lt : (1 : ℝ) / (m : ℝ) < ε / (3 * (D + 1)) :=
        lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast hm_ge)) hm₀
      have hrew : 3 / (m : ℝ) * D + 0 = 3 * D * (1 / (m : ℝ)) := by ring
      calc (3 / (m : ℝ)) * D + 0 = 3 * D * (1 / (m : ℝ)) := hrew
        _ ≤ 3 * (D + 1) * (1 / (m : ℝ)) := by
            have : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
            nlinarith
        _ < 3 * (D + 1) * (ε / (3 * (D + 1))) := mul_lt_mul_of_pos_left hm_lt (by positivity)
        _ = ε := by field_simp
  obtain ⟨z, hz⟩ := h η hη_aapo
  refine ⟨z, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt (show 0 < ε / 4 by positivity)
  have h12 : (1 / 2 : ℝ) ^ (m₀ + 1) < ε / 2 :=
    (one_div_two_pow_le_one_div m₀).trans_lt (by linarith)
  have hz_y : ∀ m : ℕ, orbitBesicovitchDist T z (y m) ≤ (1 / 2 : ℝ) ^ m := fun m ↦ by
    rw [orbitBesicovitchDist_def, besicovitchDist_def]
    refine limsup_le_of_le (limsup_avg_cobounded _ _) ?_
    filter_upwards [eventually_ge_atTop (M (m + 1)),
      eventually_atTop.mpr ((Metric.tendsto_atTop.mp hz) ((1 / 2 : ℝ) ^ (m + 2)) (by positivity)),
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ ↦ (M (m + 1) : ℝ) * D / (n : ℝ)) atTop (𝓝 0)).eventually
        (Metric.ball_mem_nhds 0 (show (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 2) by positivity))] with
      n hn hn_z hn_M
    obtain ⟨k, hk1, hk2⟩ := stage_mem_find hM0 hM_strict n
    have hk_ge : m + 1 ≤ k := by
      by_contra! hlt
      exact absurd (lt_of_le_of_lt hn (lt_of_lt_of_le hk2 (hM_strict.monotone hlt))) (lt_irrefl _)
    have hn_pos : (0 : ℝ) < n :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (hM0 ▸ hM_strict (Nat.succ_pos m)) hn)
    have hpt : ∀ j < n, dist (T^[j] z) (T^[j] (y m)) ≤
        (if j < M (m + 1) then D else 0) + dist (T^[j] z) (η j) +
          ∑ t ∈ Finset.Ico m k, dist (T^[j] (y t)) (T^[j] (y (t + 1))) := fun j hj ↦ by
      by_cases hjm : j < M (m + 1)
      · rw [ite_eq_left hjm]
        linarith [hbd (T^[j] z) (T^[j] (y m)), dist_nonneg (x := T^[j] z) (y := η j),
          Finset.sum_nonneg (s := Finset.Ico m k)
            fun t _ ↦ dist_nonneg (x := T^[j] (y t)) (y := T^[j] (y (t + 1)))]
      · rw [ite_eq_right hjm, zero_add]
        have hst_ge : m + 1 ≤ st j := by
          by_contra! hlt; exact hjm (lt_of_lt_of_le (hst j).2 (hM_strict.monotone hlt))
        have hst_le : st j ≤ k := by
          by_contra! hlt
          exact (lt_of_le_of_lt (hst j).1 (lt_trans hj hk2)).not_ge
            (hM_strict.monotone (Nat.succ_le_of_lt hlt))
        calc dist (T^[j] z) (T^[j] (y m))
            ≤ dist (T^[j] z) (η j) + dist (T^[j] (y (st j))) (T^[j] (y m)) := dist_triangle _ _ _
          _ ≤ dist (T^[j] z) (η j) + ∑ t ∈ Finset.Ico m (st j),
                dist (T^[j] (y t)) (T^[j] (y (t + 1))) :=
              add_le_add le_rfl (by
                rw [dist_comm]; exact dist_le_sum_Ico (fun t ↦ T^[j] (y t)) (by omega))
          _ ≤ dist (T^[j] z) (η j) + ∑ t ∈ Finset.Ico m k,
                dist (T^[j] (y t)) (T^[j] (y (t + 1))) :=
              add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Ico_subset_Ico_right hst_le) fun _ _ _ ↦ dist_nonneg)
    have hsum_le : (∑ j ∈ Finset.range n, dist (T^[j] z) (T^[j] (y m))) / (n : ℝ) ≤
        (M (m + 1) : ℝ) * D / (n : ℝ) + (∑ j ∈ Finset.range n, dist (T^[j] z) (η j)) / (n : ℝ) +
          ∑ t ∈ Finset.Ico m k,
            (∑ j ∈ Finset.range n, dist (T^[j] (y t)) (T^[j] (y (t + 1)))) / (n : ℝ) := by
      have h1 := Finset.sum_le_sum fun j hj ↦ hpt j (Finset.mem_range.mp hj)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm] at h1
      have hite : ∑ j ∈ Finset.range n, (if j < M (m + 1) then D else 0) ≤ (M (m + 1) : ℝ) * D := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
          ((Finset.card_le_card fun j hj ↦
            Finset.mem_range.mpr (Finset.mem_filter.mp hj).2).trans_eq
              (Finset.card_range (M (m + 1))))) hD
      rw [← Finset.sum_div, ← add_div, ← add_div]
      exact div_le_div_of_nonneg_right
        (h1.trans (add_le_add (add_le_add hite le_rfl) le_rfl)) hn_pos.le
    have hz' : (∑ j ∈ Finset.range n, dist (T^[j] z) (η j)) / (n : ℝ) < (1 / 2 : ℝ) ^ (m + 2) := by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (avg_dist_nonneg _ _ n)] at hn_z
    have hM' : (M (m + 1) : ℝ) * D / (n : ℝ) < (1 / 2 : ℝ) ^ (m + 2) := by
      rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (by positivity : 0 ≤ (M (m + 1) : ℝ) * D / (n : ℝ))] at hn_M
    have hIco_lt : ∑ t ∈ Finset.Ico m k,
        (∑ j ∈ Finset.range n, dist (T^[j] (y t)) (T^[j] (y (t + 1)))) / (n : ℝ) ≤
        (1 / 2 : ℝ) ^ (m + 1) := by
      calc ∑ t ∈ Finset.Ico m k,
            (∑ j ∈ Finset.range n, dist (T^[j] (y t)) (T^[j] (y (t + 1)))) / (n : ℝ)
          ≤ ∑ t ∈ Finset.Ico m k, (1 / 2 : ℝ) ^ (t + 2) := Finset.sum_le_sum fun t ht ↦
            (hL t n (le_trans (hLM t)
              (le_trans (hM_strict.monotone (Finset.mem_Ico.mp ht).2) hk1))).le
        _ ≤ (1 / 2 : ℝ) ^ (m + 1) := sum_Ico_one_div_two_pow_le m k
    have hpow_sum : (1 / 2 : ℝ) ^ (m + 2) + (1 / 2 : ℝ) ^ (m + 2) + (1 / 2 : ℝ) ^ (m + 1) =
        (1 / 2 : ℝ) ^ m := by rw [pow_succ, pow_succ]; ring
    linarith
  refine ⟨K (m₀ + 1), fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (orbitBesicovitchDist_nonneg _ _ _)]
  have htri := orbitBesicovitchDist_triangle T (u k) (y (m₀ + 1)) z
  have h1 := hK (m₀ + 1) k hk (φ (m₀ + 1)) (hKφ (m₀ + 1))
  have h2 := orbitBesicovitchDist_comm T z (y (m₀ + 1)) ▸ hz_y (m₀ + 1)
  have hpow2 : (1 / 2 : ℝ) ^ (m₀ + 1 + 2) ≤ (1 / 2 : ℝ) ^ (m₀ + 1) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  linarith

/-- Can–Trilles characterization (`[CT, Thm. 4.5]`): a continuous surjection on a compact metric
space has the asymptotic average shadowing property iff it is Besicovitch complete and has the
average shadowing property. -/
theorem hasAsymptoticAvgShadowing_iff_isBesicovitchComplete_and_hasAvgShadowing {X : Type*}
    [MetricSpace X] [CompactSpace X] {T : X → X} (hT : Continuous T)
    (hsurj : Function.Surjective T) :
    HasAsymptoticAvgShadowing T ↔ IsBesicovitchComplete T ∧ HasAvgShadowing T := by
  refine ⟨fun h ↦ ⟨HasAsymptoticAvgShadowing.isBesicovitchComplete h,
    HasAsymptoticAvgShadowing.hasAvgShadowing hT h⟩, fun ⟨hbc, hasp⟩ x hx ↦ ?_⟩
  have hcm : IsChainMixing T := HasAvgShadowing.isChainMixing hT hsurj hasp
  have hpo := (hasAvgShadowing_iff_pseudoOrbit_of_isChainMixing hcm).mp hasp
  let ε : ℕ → ℝ := fun m ↦ (1 / 2 : ℝ) ^ (m + 2)
  have hε : ∀ m, 0 < ε m := fun m ↦ by positivity
  choose δ hδ hsh using fun m ↦ hpo (ε m) (hε m)
  have hx_dens : ∀ m, upperAsymptoticDensity {j : ℕ | δ m ≤ dist (T (x j)) (x (j + 1))} = 0 :=
    fun m ↦ upperAsymptoticDensity_eq_zero_of_tendsto_cesaro hx (hδ m)
  choose η hη hsplice using fun m ↦ exists_deltaPseudoOrbit_besicovitchDist_lt_of_isChainMixing
    hcm (hδ m) (hε m)
  choose y hy_po hy_bes using fun m ↦ hsplice m x (by rw [hx_dens m]; exact hη m)
  choose u hu using fun m ↦ hsh m (y m) (hy_po m)
  have hu_orb : ∀ m, besicovitchDist (fun j ↦ T^[j] (u m)) x < 2 * ε m := fun m ↦ by
    have htri := besicovitchDist_triangle (fun j ↦ T^[j] (u m)) (y m) x
    rw [besicovitchDist_comm (y m) x] at htri
    have hum : besicovitchDist (fun j ↦ T^[j] (u m)) (y m) < ε m := (hu m).2
    linarith [hy_bes m]
  have hε_lt : ∀ {K m : ℕ} {θ : ℝ}, K ≤ m → 1 / ((K : ℝ) + 1) < θ → ε m < θ :=
    fun {K m _} hKm hKθ ↦
      ((one_div_two_pow_le_one_div (m + 1)).trans (one_div_le_one_div_of_le (by positivity)
        (by push_cast; exact_mod_cast (by omega : K + 1 ≤ m + 1 + 1)))).trans_lt hKθ
  have hu_cauchy : ∀ θ > 0, ∃ K : ℕ, ∀ p ≥ K, ∀ q ≥ K, orbitBesicovitchDist T (u p) (u q) < θ := by
    intro θ hθ; obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt (show 0 < θ / 4 by positivity)
    refine ⟨K₀, fun p hp q hq ↦ ?_⟩
    have htri := besicovitchDist_triangle (fun j ↦ T^[j] (u p)) x (fun j ↦ T^[j] (u q))
    rw [besicovitchDist_comm x] at htri; rw [orbitBesicovitchDist_def]
    linarith [hu_orb p, hu_orb q, hε_lt hp hK₀, hε_lt hq hK₀]
  obtain ⟨z, hz⟩ := hbc u hu_cauchy
  refine ⟨z, tendsto_cesaro_zero_of_besicovitchDist_eq_zero
    (le_antisymm ?_ (besicovitchDist_nonneg _ _))⟩
  refine le_of_forall_pos_le_add fun θ hθ ↦ ?_
  rw [zero_add]
  obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp hz) (θ / 2) (half_pos hθ)
  obtain ⟨K₂, hK₂⟩ := exists_nat_one_div_lt (show 0 < θ / 4 by positivity)
  let m := max K₁ K₂
  have h1 := hK₁ m (le_max_left _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (orbitBesicovitchDist_nonneg _ _ _),
    orbitBesicovitchDist_def, besicovitchDist_comm] at h1
  have htri := besicovitchDist_triangle (fun j ↦ T^[j] z) (fun j ↦ T^[j] (u m)) x
  linarith [hu_orb m, hε_lt (le_max_right K₁ K₂) hK₂]

end BesicovitchCompleteness

/-! ### Concrete positive and sharpness witnesses -/

section ConcreteWitnesses

private lemma orbitBesicovitchDist_eq_dist_of_isometry {X : Type*} [PseudoMetricSpace X]
    {T : X → X} (hT : ∀ x y : X, dist (T x) (T y) = dist x y) (a b : X) :
    orbitBesicovitchDist T a b = dist a b := by
  have hiter : ∀ j : ℕ, dist (T^[j] a) (T^[j] b) = dist a b := fun j ↦ by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hT, ih]
  rw [orbitBesicovitchDist_def, besicovitchDist_def]
  have hev : (fun n : ℕ ↦ (∑ j ∈ Finset.range n, dist (T^[j] a) (T^[j] b)) / (n : ℝ)) =ᶠ[atTop]
      fun _ ↦ dist a b := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [hiter, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_div_cancel_left₀ (dist a b) (Nat.cast_ne_zero.mpr (by omega))
  exact (tendsto_const_nhds.congr' hev.symm).limsup_eq

/-- **Positive & sharpness witness**: Boolean negation `(! ·)` on `Bool` with
`Dynamics.boolDiscreteMetricSpace` is Besicovitch complete (even though it fails average shadowing
and chain mixing). -/
theorem isBesicovitchComplete_not_bool :
    let _ : MetricSpace Bool := boolDiscreteMetricSpace
    IsBesicovitchComplete (fun b : Bool ↦ !b) :=
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  fun u hu ↦ by
    have hiso : ∀ a b : Bool, dist (!a) (!b) = dist a b := fun a b ↦ by cases a <;> cases b <;> rfl
    obtain ⟨K, hK⟩ := hu (1 / 2) (by norm_num)
    refine ⟨u K, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop K] with k hk
    have hlt : dist (u k) (u K) < 1 / 2 := by
      rw [← orbitBesicovitchDist_eq_dist_of_isometry hiso]; exact hK k hk K le_rfl
    have heq : u k = u K := by
      change (if u k = u K then (0 : ℝ) else 1) < 1 / 2 at hlt
      by_contra hne; rw [ite_eq_right hne] at hlt; norm_num at hlt
    rw [heq, orbitBesicovitchDist_self]

/-- **Negative witness**: the identity map on the open unit interval `(0, 1)` is not Besicovitch
complete, showing that completeness of the underlying space is essential. -/
theorem not_isBesicovitchComplete_id_Ioo :
    ¬ IsBesicovitchComplete (id : Set.Ioo (0 : ℝ) 1 → Set.Ioo (0 : ℝ) 1) := by
  intro hbc
  let u : ℕ → Set.Ioo (0 : ℝ) 1 := fun k ↦
    ⟨1 / ((k : ℝ) + 2), by positivity, by
      rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]⟩
  have hiso : ∀ a b : Set.Ioo (0 : ℝ) 1, dist (id a) (id b) = dist a b := fun _ _ ↦ rfl
  have huc : ∀ ε > 0, ∃ K : ℕ, ∀ p ≥ K, ∀ q ≥ K, orbitBesicovitchDist id (u p) (u q) < ε := by
    intro ε hε; obtain ⟨K, hK⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨K, fun p hp q hq ↦ ?_⟩
    rw [orbitBesicovitchDist_eq_dist_of_isometry hiso, Subtype.dist_eq, Real.dist_eq]
    have hp' : 1 / ((p : ℝ) + 2) < ε / 2 := lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity) (by
        have : (K : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp; linarith)) hK
    have hq' : 1 / ((q : ℝ) + 2) < ε / 2 := lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity) (by
        have : (K : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq; linarith)) hK
    have h1 : (0 : ℝ) ≤ 1 / ((p : ℝ) + 2) := by positivity
    have h2 : (0 : ℝ) ≤ 1 / ((q : ℝ) + 2) := by positivity
    exact (abs_sub_le _ 0 _).trans_lt <| by
      rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg h1, abs_of_nonneg h2]; linarith
  obtain ⟨z, hz⟩ := hbc u huc
  have hz_pos : 0 < (z : ℝ) := z.2.1
  obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp hz) ((z : ℝ) / 2) (half_pos hz_pos)
  obtain ⟨K₂, hK₂⟩ := exists_nat_one_div_lt (half_pos hz_pos)
  let k := max K₁ K₂
  have h1 := hK₁ k (le_max_left _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (orbitBesicovitchDist_nonneg _ _ _),
    orbitBesicovitchDist_eq_dist_of_isometry hiso, Subtype.dist_eq, Real.dist_eq] at h1
  have hk2 : 1 / ((k : ℝ) + 2) < (z : ℝ) / 2 := lt_of_le_of_lt
    (one_div_le_one_div_of_le (by positivity) (by
      have : (K₂ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_max_right _ _); linarith)) hK₂
  have habs := neg_le_abs (1 / ((k : ℝ) + 2) - (z : ℝ))
  linarith

/-- **Sharpness witness**: Boolean negation `(! ·)` on `Bool` with
`Dynamics.boolDiscreteMetricSpace` satisfies the shadowing property. -/
theorem hasShadowing_not_bool :
    let _ : MetricSpace Bool := boolDiscreteMetricSpace
    HasShadowing (fun b : Bool ↦ !b) :=
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  fun ε hε ↦ by
    refine ⟨1 / 2, by norm_num, fun x hx ↦ ⟨x 0, fun n ↦ ?_⟩⟩
    have hEq : ∀ k : ℕ, (fun b : Bool ↦ !b)^[k] (x 0) = x k := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        have hlt := hx k; change (if (!x k) = x (k + 1) then (0 : ℝ) else 1) < 1 / 2 at hlt
        by_contra hne; rw [ite_eq_right hne] at hlt; norm_num at hlt
    rw [hEq n, dist_self]; exact hε

/-- **Sharpness witness**: Boolean negation `(! ·)` on `Bool` with
`Dynamics.boolDiscreteMetricSpace` is not chain mixing. -/
theorem not_isChainMixing_not_bool :
    let _ : MetricSpace Bool := boolDiscreteMetricSpace
    ¬ IsChainMixing (fun b : Bool ↦ !b) :=
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  fun h ↦ by
    obtain ⟨M, _, hcm⟩ := h (1 / 2) (by norm_num)
    obtain ⟨z, hz0, hzM, hz⟩ := hcm false false (2 * M + 1) (by omega)
    have hpar : ∀ k ≤ 2 * M + 1, z k = decide (k % 2 = 1) := fun k hk ↦ by
      induction k with
      | zero => simpa using hz0
      | succ k ih =>
        have hstep := hz k (Nat.lt_of_succ_le hk)
        change (if (!z k) = z (k + 1) then (0 : ℝ) else 1) ≤ 1 / 2 at hstep
        have hstep' : (!z k) = z (k + 1) := by
          by_contra hne; rw [ite_eq_right hne] at hstep; norm_num at hstep
        rw [← hstep', ih (Nat.le_of_succ_le hk)]
        rcases Nat.mod_two_eq_zero_or_one k with hk2 | hk2 <;> simp [hk2, Nat.add_mod]
    have h1 := hpar (2 * M + 1) le_rfl
    rw [hzM, show (2 * M + 1) % 2 = 1 by omega] at h1; cases h1

/-- **Sharpness witness**: Boolean negation `(! ·)` on `Bool` with
`Dynamics.boolDiscreteMetricSpace` does not satisfy average shadowing. -/
theorem not_hasAvgShadowing_not_bool :
    let _ : MetricSpace Bool := boolDiscreteMetricSpace
    ¬ HasAvgShadowing (fun b : Bool ↦ !b) :=
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  fun h ↦ not_isChainMixing_not_bool
    (HasAvgShadowing.isChainMixing continuous_of_discreteTopology
      (fun b ↦ ⟨!b, Bool.not_not b⟩) h)

/-- **Sharpness witness**: Boolean negation `(! ·)` on `Bool` with
`Dynamics.boolDiscreteMetricSpace` does not satisfy asymptotic average shadowing. -/
theorem not_hasAsymptoticAvgShadowing_not_bool :
    let _ : MetricSpace Bool := boolDiscreteMetricSpace
    ¬ HasAsymptoticAvgShadowing (fun b : Bool ↦ !b) :=
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  fun h ↦ not_hasAvgShadowing_not_bool
    (HasAsymptoticAvgShadowing.hasAvgShadowing continuous_of_discreteTopology h)

end ConcreteWitnesses
end Dynamics
