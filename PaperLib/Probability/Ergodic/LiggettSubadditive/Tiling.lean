module

public import Mathlib.Analysis.Subadditive
public import Mathlib.Probability.IdentDistrib

import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Fekete Asymptotics, Steele–Liggett Greedy Tiling, and Guarded Extended Expectations

Deterministic combinatorial, asymptotic, measurability, and extended-real expectation
infrastructure underlying Liggett's improved superadditive and subadditive ergodic theorems:

- Positive-horizon superadditive and subadditive real sequences
  (`PaperLib.ProbabilityTheory.IsSuperadditiveSeq`,
  `PaperLib.ProbabilityTheory.IsSubadditiveSeq`), guarded real slopes
  (`PaperLib.ProbabilityTheory.superadditiveSeqLim`,
  `PaperLib.ProbabilityTheory.subadditiveSeqLim`), and Fekete sequence limit lemmas on `ℝ` and
  `EReal` (including extended-valued sequences avoiding `⊥` or `⊤`).
- Zero-anchored superadditive and subadditive deterministic arrays
  (`PaperLib.ProbabilityTheory.IsZeroSuperadditiveArray`,
  `PaperLib.ProbabilityTheory.IsZeroSubadditiveArray`), fixed-scale block decompositions
  (`PaperLib.ProbabilityTheory.superadditiveBlockAvg`,
  `PaperLib.ProbabilityTheory.subadditiveBlockAvg`), Steele–Liggett finite-lookahead greedy
  tiling lower and upper bounds (`PaperLib.ProbabilityTheory.superadditive_greedy_lower_bound`,
  `PaperLib.ProbabilityTheory.subadditive_greedy_upper_bound`), and shift monotonicity of
  asymptotic upper growth rates (`PaperLib.ProbabilityTheory.upperGrowthRate_shift_le`).
- Guarded extended-real expectations (`PaperLib.ProbabilityTheory.posExpectation`,
  `PaperLib.ProbabilityTheory.negExpectation`, `PaperLib.ProbabilityTheory.erealIntegral`)
  avoiding `⊤ - ⊤` indeterminacy whenever either positive or negative part has finite Lebesgue
  integral, together with Bochner integral agreement, monotonicity, additivity,
  superadditivity/subadditivity, and distributional invariance.
- Nontrivial positive and negative separation witnesses for sequences, arrays, and extended-real
  integrals.

## Main declarations

- `PaperLib.ProbabilityTheory.IsSuperadditiveSeq`,
  `PaperLib.ProbabilityTheory.IsSubadditiveSeq`,
  `PaperLib.ProbabilityTheory.superadditiveSeqLim`,
  `PaperLib.ProbabilityTheory.subadditiveSeqLim`,
  `PaperLib.ProbabilityTheory.IsSuperadditiveSeq.tendsto_div_superadditiveSeqLim`,
  `PaperLib.ProbabilityTheory.IsSuperadditiveSeq.tendsto_ereal_div_iSup`,
  `PaperLib.ProbabilityTheory.IsSubadditiveSeq.tendsto_div_subadditiveSeqLim`,
  `PaperLib.ProbabilityTheory.IsSubadditiveSeq.tendsto_ereal_div_iInf`,
  `PaperLib.ProbabilityTheory.tendsto_ereal_div_iSup_of_superadditive`,
  `PaperLib.ProbabilityTheory.tendsto_ereal_div_iInf_of_subadditive`: real and `EReal` Fekete
  limit lemmas.
- `PaperLib.ProbabilityTheory.IsZeroSuperadditiveArray`,
  `PaperLib.ProbabilityTheory.IsZeroSubadditiveArray`,
  `PaperLib.ProbabilityTheory.superadditive_block_decomp_le`,
  `PaperLib.ProbabilityTheory.subadditive_block_decomp_ge`,
  `PaperLib.ProbabilityTheory.superadditiveBlockAvg`,
  `PaperLib.ProbabilityTheory.subadditiveBlockAvg`: fixed-scale deterministic block
  decompositions.
- `PaperLib.ProbabilityTheory.greedyStepDefect`,
  `PaperLib.ProbabilityTheory.greedyStepPenalty`,
  `PaperLib.ProbabilityTheory.superadditive_greedy_lower_bound`,
  `PaperLib.ProbabilityTheory.subadditive_greedy_upper_bound`,
  `PaperLib.ProbabilityTheory.upperGrowthRate`, `PaperLib.ProbabilityTheory.clampedUpperRate`,
  `PaperLib.ProbabilityTheory.seqGreedyPenalty`: Steele–Liggett finite-lookahead greedy tiling
  and clamped upper growth rates.
- `PaperLib.ProbabilityTheory.posExpectation`, `PaperLib.ProbabilityTheory.negExpectation`,
  `PaperLib.ProbabilityTheory.erealIntegral`,
  `PaperLib.ProbabilityTheory.erealIntegral_eq_integral_of_integrable`,
  `PaperLib.ProbabilityTheory.erealIntegral_add`,
  `PaperLib.ProbabilityTheory.erealIntegral_add_le`,
  `PaperLib.ProbabilityTheory.erealIntegral_le_add`: guarded extended-real expectation API.

## References

- T. M. Liggett, *An Improved Subadditive Ergodic Theorem*, Ann. Probab. 13 (1985), 1279-1285,
  `doi:10.1214/aop/1176992811`.
- T. M. Liggett, *Interacting Particle Systems*, Springer, 1985,
  `doi:10.1007/978-1-4613-8542-4`.
- J. F. C. Kingman, *Subadditive Ergodic Theory*, Ann. Probab. 1 (1973), 883-899,
  `doi:10.1214/aop/1176996798`.
- O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  `doi:10.1007/978-3-030-61871-1`.
-/

public section

open Filter Finset Function MeasureTheory _root_.ProbabilityTheory
open scoped ENNReal Pointwise Topology

namespace PaperLib.ProbabilityTheory

section FeketeLemmas

private lemma ereal_coe_div_natCast (r : ℝ) (n : ℕ) :
    ((r / (n : ℝ) : ℝ) : EReal) = (r : EReal) / (n : EReal) := by
  rw [EReal.coe_div, EReal.coe_natCast]

private lemma ereal_neg_div_natCast (z : EReal) (n : ℕ) :
    (-z) / (n : EReal) = -(z / (n : EReal)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn_pos : (0 : EReal) < (n : EReal) := by exact_mod_cast hn
  have hn_top : (n : EReal) ≠ ⊤ := EReal.coe_ne_top n
  induction z with
  | bot =>
    rw [EReal.neg_bot, EReal.top_div_of_pos_ne_top hn_pos hn_top,
      EReal.bot_div_of_pos_ne_top hn_pos hn_top, EReal.neg_bot]
  | coe r =>
    rw [← EReal.coe_neg, ← ereal_coe_div_natCast, ← ereal_coe_div_natCast, neg_div, EReal.coe_neg]
  | top =>
    rw [EReal.neg_top, EReal.bot_div_of_pos_ne_top hn_pos hn_top,
      EReal.top_div_of_pos_ne_top hn_pos hn_top, EReal.neg_top]

private lemma ereal_iSup_neg {ι : Sort*} (f : ι → EReal) : (⨆ i, -f i) = -⨅ i, f i := by
  refine le_antisymm (iSup_le fun i ↦ EReal.neg_le_neg_iff.mpr (iInf_le f i)) ?_
  rw [← EReal.neg_le_neg_iff, neg_neg]
  exact le_iInf fun i ↦ by
    rw [← EReal.neg_le_neg_iff, neg_neg]
    exact le_iSup (fun j ↦ -f j) i

private lemma ereal_neg_add_of_ne_top {a b : EReal} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    -(a + b) = -a + -b := by
  induction a with
  | bot =>
    rw [EReal.bot_add, EReal.neg_bot]
    exact (EReal.top_add_of_ne_bot fun h ↦ hb (EReal.neg_eq_bot_iff.mp h)).symm
  | coe r =>
    induction b with
    | bot =>
      rw [EReal.add_bot, EReal.neg_bot, ← EReal.coe_neg]
      exact (EReal.add_top_of_ne_bot (EReal.coe_ne_bot (-r))).symm
    | coe s => simp [← EReal.coe_add, ← EReal.coe_neg, neg_add_rev, add_comm]
    | top => exact (hb rfl).elim
  | top => exact (ha rfl).elim

/-- A sequence `u : ℕ → ℝ` is *superadditive on positive horizons* if `u m + u n ≤ u (m + n)` for
all `m, n ≥ 1`. -/
@[expose] def IsSuperadditiveSeq (u : ℕ → ℝ) : Prop :=
  ∀ ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n → u m + u n ≤ u (m + n)

lemma isSuperadditiveSeq_def (u : ℕ → ℝ) :
    IsSuperadditiveSeq u = ∀ ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n → u m + u n ≤ u (m + n) := rfl

@[grind =]
lemma isSuperadditiveSeq_iff {u : ℕ → ℝ} :
    IsSuperadditiveSeq u ↔ ∀ ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n → u m + u n ≤ u (m + n) := Iff.rfl

/-- A sequence `u : ℕ → ℝ` is *subadditive on positive horizons* if `u (m + n) ≤ u m + u n` for
all `m, n ≥ 1`. -/
@[expose] def IsSubadditiveSeq (u : ℕ → ℝ) : Prop :=
  ∀ ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n → u (m + n) ≤ u m + u n

lemma isSubadditiveSeq_def (u : ℕ → ℝ) :
    IsSubadditiveSeq u = ∀ ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n → u (m + n) ≤ u m + u n := rfl

@[grind =]
lemma isSubadditiveSeq_iff {u : ℕ → ℝ} :
    IsSubadditiveSeq u ↔ ∀ ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n → u (m + n) ≤ u m + u n := Iff.rfl

lemma isSubadditiveSeq_neg_iff {u : ℕ → ℝ} : IsSubadditiveSeq (-u) ↔ IsSuperadditiveSeq u := by
  simp only [isSubadditiveSeq_iff, isSuperadditiveSeq_iff, Pi.neg_apply]
  exact forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

lemma isSuperadditiveSeq_neg_iff {u : ℕ → ℝ} : IsSuperadditiveSeq (-u) ↔ IsSubadditiveSeq u := by
  rw [← isSubadditiveSeq_neg_iff, neg_neg]

/-- Every `Subadditive` sequence on `ℕ` is subadditive on positive horizons. -/
theorem IsSubadditiveSeq.of_subadditive {u : ℕ → ℝ} (hu : Subadditive u) : IsSubadditiveSeq u :=
  fun m n _ _ ↦ hu m n

/-- Extending a positive-horizon subadditive sequence by `0` at `0` yields a `Subadditive`
sequence on all of `ℕ`. -/
theorem IsSubadditiveSeq.subadditive_zeroExtend {u : ℕ → ℝ} (hu : IsSubadditiveSeq u) :
    Subadditive (fun n : ℕ ↦ if n = 0 then 0 else u n) := by
  intro m n
  rcases eq_or_ne m 0 with rfl | hm0; · simp
  rcases eq_or_ne n 0 with rfl | hn0; · simp
  have hmn0 : m + n ≠ 0 := by omega
  simp only [hm0, hn0, hmn0, ↓reduceIte]
  exact hu (Nat.one_le_iff_ne_zero.mpr hm0) (Nat.one_le_iff_ne_zero.mpr hn0)

/-- Real *superadditive asymptotic slope* `sSup ((fun n ↦ u n / n) '' Set.Ici 1)` of `u : ℕ → ℝ`,
guarded in `ℝ` by `BddAbove ((fun n : ℕ ↦ u n / (n : ℝ)) '' Set.Ici 1)`. -/
noncomputable def superadditiveSeqLim (u : ℕ → ℝ) : ℝ :=
  sSup ((fun n : ℕ ↦ u n / (n : ℝ)) '' Set.Ici 1)

lemma superadditiveSeqLim_def (u : ℕ → ℝ) :
    superadditiveSeqLim u = sSup ((fun n : ℕ ↦ u n / (n : ℝ)) '' Set.Ici 1) := by
  rw [superadditiveSeqLim]

/-- The real *subadditive asymptotic slope* `sInf ((fun n ↦ u n / n) '' Set.Ici 1)` of `u : ℕ → ℝ`,
guarded in `ℝ` by `BddBelow ((fun n : ℕ ↦ u n / (n : ℝ)) '' Set.Ici 1)`. -/
noncomputable def subadditiveSeqLim (u : ℕ → ℝ) : ℝ :=
  sInf ((fun n : ℕ ↦ u n / (n : ℝ)) '' Set.Ici 1)

lemma subadditiveSeqLim_def (u : ℕ → ℝ) :
    subadditiveSeqLim u = sInf ((fun n : ℕ ↦ u n / (n : ℝ)) '' Set.Ici 1) := by
  rw [subadditiveSeqLim]

@[simp]
lemma superadditiveSeqLim_neg (u : ℕ → ℝ) :
    superadditiveSeqLim (-u) = -subadditiveSeqLim u := by
  have hset : ((fun n : ℕ ↦ (-u) n / (n : ℝ)) '' Set.Ici 1) =
      -((fun n : ℕ ↦ u n / (n : ℝ)) '' Set.Ici 1) := by
    ext x; simp only [Set.mem_image, Set.mem_Ici, Set.mem_neg, Pi.neg_apply, neg_div]
    exact ⟨fun ⟨n, hn, hx⟩ ↦ ⟨n, hn, by linarith⟩, fun ⟨n, hn, hx⟩ ↦ ⟨n, hn, by linarith⟩⟩
  rw [superadditiveSeqLim_def, subadditiveSeqLim_def, hset, Real.sSup_neg]

@[simp]
lemma subadditiveSeqLim_neg (u : ℕ → ℝ) :
    subadditiveSeqLim (-u) = -superadditiveSeqLim u := by
  rw [← neg_inj, ← superadditiveSeqLim_neg, neg_neg, neg_neg]

/-- Upper boundedness of `{u n / n : n ≥ 1}` is equivalent to a linear upper bound `u n ≤ C * n`
for all `n ≥ 1`. -/
theorem bddAbove_div_Ici_iff (u : ℕ → ℝ) :
    BddAbove ((fun n : ℕ ↦ u n / (n : ℝ)) '' Set.Ici 1) ↔
      ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → u n ≤ C * (n : ℝ) := by
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun n hn ↦ (div_le_iff₀ (Nat.cast_pos.mpr hn)).mp (hC ⟨n, hn, rfl⟩)⟩,
    fun ⟨C, hC⟩ ↦ ⟨C, ?_⟩⟩
  rintro _ ⟨n, hn, rfl⟩; exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (hC n hn)

/-- Lower boundedness of `{u n / n : n ≥ 1}` is equivalent to a linear lower bound `c * n ≤ u n`
for all `n ≥ 1`. -/
theorem bddBelow_div_Ici_iff (u : ℕ → ℝ) :
    BddBelow ((fun n : ℕ ↦ u n / (n : ℝ)) '' Set.Ici 1) ↔
      ∃ c : ℝ, ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ≤ u n := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun n hn ↦ (le_div_iff₀ (Nat.cast_pos.mpr hn)).mp (hc ⟨n, hn, rfl⟩)⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩
  rintro _ ⟨n, hn, rfl⟩; exact (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr (hc n hn)

/-- When `{u k / k : k ≥ 1}` is bounded above, `u n / n ≤ superadditiveSeqLim u` for all `n ≥ 1`. -/
theorem le_superadditiveSeqLim {u : ℕ → ℝ}
    (hbdd : BddAbove ((fun k : ℕ ↦ u k / (k : ℝ)) '' Set.Ici 1)) {n : ℕ} (hn : 1 ≤ n) :
    u n / (n : ℝ) ≤ superadditiveSeqLim u :=
  le_csSup hbdd ⟨n, hn, rfl⟩

/-- When `{u k / k : k ≥ 1}` is bounded below, `subadditiveSeqLim u ≤ u n / n` for all `n ≥ 1`. -/
theorem subadditiveSeqLim_le {u : ℕ → ℝ}
    (hbdd : BddBelow ((fun k : ℕ ↦ u k / (k : ℝ)) '' Set.Ici 1)) {n : ℕ} (hn : 1 ≤ n) :
    subadditiveSeqLim u ≤ u n / (n : ℝ) :=
  csInf_le hbdd ⟨n, hn, rfl⟩

/-- **Fekete's Subadditive Lemma (positive-horizon bounded-below form)**: if `u : ℕ → ℝ` is
subadditive on positive horizons and `{u n / n : n ≥ 1}` is bounded below, then `u n / n`
converges to `subadditiveSeqLim u` as `n → ∞`. -/
theorem IsSubadditiveSeq.tendsto_div_subadditiveSeqLim {u : ℕ → ℝ} (hu : IsSubadditiveSeq u)
    (hbdd : BddBelow ((fun n : ℕ ↦ u n / (n : ℝ)) '' Set.Ici 1)) :
    Tendsto (fun n : ℕ ↦ u n / (n : ℝ)) atTop (𝓝 (subadditiveSeqLim u)) := by
  let v : ℕ → ℝ := fun n ↦ if n = 0 then 0 else u n
  have hv : Subadditive v := hu.subadditive_zeroExtend
  obtain ⟨c, hc⟩ := hbdd
  have hbdd_v : BddBelow (Set.range fun n : ℕ ↦ v n / (n : ℝ)) := by
    refine ⟨min c 0, ?_⟩; rintro _ ⟨n, rfl⟩
    rcases eq_or_ne n 0 with rfl | hn0; · simp [v]
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    simpa [v, hn0] using (min_le_left c 0).trans (hc ⟨n, hn, rfl⟩)
  have htend := hv.tendsto_lim hbdd_v
  have hlim_eq : hv.lim = subadditiveSeqLim u := by
    refine le_antisymm (le_csInf (Set.nonempty_Ici.image _) ?_) ?_
    · rintro _ ⟨n, hn, rfl⟩
      have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
      simpa [v, hn0] using hv.lim_le_div hbdd_v hn0
    · refine ge_of_tendsto htend ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : n ≠ 0 := by omega
      simpa [v, hn0] using subadditiveSeqLim_le ⟨c, hc⟩ hn
  rw [← hlim_eq]
  refine htend.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn0; simp [v, hn0]

/-- **Fekete's Superadditive Lemma (positive-horizon bounded-above form)**: if `u : ℕ → ℝ` is
superadditive on positive horizons and `{u n / n : n ≥ 1}` is bounded above, then `u n / n`
converges to `superadditiveSeqLim u` as `n → ∞`. -/
theorem IsSuperadditiveSeq.tendsto_div_superadditiveSeqLim {u : ℕ → ℝ} (hu : IsSuperadditiveSeq u)
    (hbdd : BddAbove ((fun n : ℕ ↦ u n / (n : ℝ)) '' Set.Ici 1)) :
    Tendsto (fun n : ℕ ↦ u n / (n : ℝ)) atTop (𝓝 (superadditiveSeqLim u)) := by
  obtain ⟨C, hC⟩ := (bddAbove_div_Ici_iff u).mp hbdd
  have hbdd_neg : BddBelow ((fun n : ℕ ↦ (-u) n / (n : ℝ)) '' Set.Ici 1) :=
    (bddBelow_div_Ici_iff (-u)).mpr ⟨-C, fun n hn ↦ by simp only [Pi.neg_apply]; linarith [hC n hn]⟩
  have ht := ((isSubadditiveSeq_neg_iff.mpr hu).tendsto_div_subadditiveSeqLim hbdd_neg).neg
  rw [← superadditiveSeqLim_neg, neg_neg] at ht
  exact ht.congr fun n ↦ by simp [neg_div]

private lemma subadditive_eventually_div_lt_of_div_lt {u : ℕ → ℝ} (hu : IsSubadditiveSeq u)
    {L : ℝ} {n : ℕ} (hn : 1 ≤ n) (hL : u n / (n : ℝ) < L) :
    ∀ᶠ p in atTop, u p / (p : ℝ) < L := by
  let v : ℕ → ℝ := fun k ↦ if k = 0 then 0 else u k
  have hv : Subadditive v := hu.subadditive_zeroExtend
  have hn0 : n ≠ 0 := by omega
  have hL_exp : (v n).exp ^ (n : ℝ)⁻¹ < L.exp := by
    rw [← Real.exp_mul, ← div_eq_mul_inv, Real.exp_lt_exp]; simpa [v, hn0] using hL
  filter_upwards [hv.submultiplicative_exp.eventually_rpow_lt_of_rpow_lt
    (fun _ ↦ (Real.exp_pos _).le) hn0 hL_exp, eventually_ne_atTop 0] with p hp hp0
  rw [← Real.exp_mul, ← div_eq_mul_inv, Real.exp_lt_exp] at hp; simpa [v, hp0] using hp

/-- **Fekete's Subadditive Lemma (unbounded-below branch)**: if `u : ℕ → ℝ` is subadditive on
positive horizons and `{u n / n : n ≥ 1}` is not bounded below, then `u n / n → -∞`. -/
theorem IsSubadditiveSeq.tendsto_div_atBot_of_not_bddBelow {u : ℕ → ℝ} (hu : IsSubadditiveSeq u)
    (hub : ¬ BddBelow ((fun n : ℕ ↦ u n / (n : ℝ)) '' Set.Ici 1)) :
    Tendsto (fun n : ℕ ↦ u n / (n : ℝ)) atTop atBot := by
  rw [tendsto_atBot]; intro b
  obtain ⟨n, hn, hbn⟩ : ∃ n : ℕ, 1 ≤ n ∧ u n / (n : ℝ) < b := by
    by_contra! hle; exact hub ⟨b, by rintro _ ⟨n, hn, rfl⟩; exact hle n hn⟩
  exact (subadditive_eventually_div_lt_of_div_lt hu hn hbn).mono fun _ hp ↦ hp.le

/-- **Fekete's Superadditive Lemma (unbounded-above branch)**: if `u : ℕ → ℝ` is superadditive on
positive horizons and `{u n / n : n ≥ 1}` is not bounded above, then `u n / n → +∞`. -/
theorem IsSuperadditiveSeq.tendsto_div_atTop_of_not_bddAbove {u : ℕ → ℝ} (hu : IsSuperadditiveSeq u)
    (hub : ¬ BddAbove ((fun n : ℕ ↦ u n / (n : ℝ)) '' Set.Ici 1)) :
    Tendsto (fun n : ℕ ↦ u n / (n : ℝ)) atTop atTop := by
  have hub_neg : ¬ BddBelow ((fun n : ℕ ↦ (-u) n / (n : ℝ)) '' Set.Ici 1) := fun h ↦ by
    obtain ⟨c, hc⟩ := (bddBelow_div_Ici_iff (-u)).mp h
    exact hub ((bddAbove_div_Ici_iff u).mpr ⟨-c, fun n hn ↦ by
      have hcn := hc n hn; simp only [Pi.neg_apply] at hcn; linarith⟩)
  have ht := (isSubadditiveSeq_neg_iff.mpr hu).tendsto_div_atBot_of_not_bddBelow hub_neg
  exact (tendsto_neg_atBot_atTop.comp ht).congr fun n ↦ by simp [neg_div]

/-- When `{u n / n : n ≥ 1}` is bounded above, `(superadditiveSeqLim u : EReal)` equals
`⨆ n : {n : ℕ // 1 ≤ n}, (u n.1 : EReal) / (n.1 : EReal)`. -/
theorem coe_superadditiveSeqLim_eq_iSup {u : ℕ → ℝ}
    (hbdd : BddAbove ((fun n : ℕ ↦ u n / (n : ℝ)) '' Set.Ici 1)) :
    (superadditiveSeqLim u : EReal) =
      ⨆ n : {n : ℕ // 1 ≤ n}, (u n.1 : EReal) / (n.1 : EReal) := by
  refine le_antisymm ?_ (iSup_le fun n ↦ ?_)
  · set M : EReal := ⨆ n : {n : ℕ // 1 ≤ n}, (u n.1 : EReal) / (n.1 : EReal)
    have hM_le : M ≤ (superadditiveSeqLim u : EReal) := iSup_le fun n ↦ by
      rw [← ereal_coe_div_natCast, EReal.coe_le_coe_iff]
      exact le_superadditiveSeqLim hbdd n.2
    have hMt : M ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hM_le
    have hMb : M ≠ ⊥ := by
      have h1 : ((u 1 / ((1 : ℕ) : ℝ) : ℝ) : EReal) ≤ M := by
        rw [ereal_coe_div_natCast]
        exact le_iSup (fun n : {n : ℕ // 1 ≤ n} ↦ (u n.1 : EReal) / (n.1 : EReal)) ⟨1, le_rfl⟩
      exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h1
    rw [← EReal.coe_toReal hMt hMb, EReal.coe_le_coe_iff, superadditiveSeqLim_def]
    refine csSup_le (Set.nonempty_Ici.image _) ?_
    rintro _ ⟨n, hn, rfl⟩
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hMt hMb, ereal_coe_div_natCast]
    exact le_iSup (fun k : {k : ℕ // 1 ≤ k} ↦ (u k.1 : EReal) / (k.1 : EReal)) ⟨n, hn⟩
  · rw [← ereal_coe_div_natCast, EReal.coe_le_coe_iff]
    exact le_superadditiveSeqLim hbdd n.2

/-- When `{u n / n : n ≥ 1}` is bounded below, `(subadditiveSeqLim u : EReal)` equals
`⨅ n : {n : ℕ // 1 ≤ n}, (u n.1 : EReal) / (n.1 : EReal)`. -/
theorem coe_subadditiveSeqLim_eq_iInf {u : ℕ → ℝ}
    (hbdd : BddBelow ((fun n : ℕ ↦ u n / (n : ℝ)) '' Set.Ici 1)) :
    (subadditiveSeqLim u : EReal) =
      ⨅ n : {n : ℕ // 1 ≤ n}, (u n.1 : EReal) / (n.1 : EReal) := by
  obtain ⟨c, hc⟩ := (bddBelow_div_Ici_iff u).mp hbdd
  have hbdd_neg : BddAbove ((fun n : ℕ ↦ (-u) n / (n : ℝ)) '' Set.Ici 1) :=
    (bddAbove_div_Ici_iff (-u)).mpr ⟨-c, fun n hn ↦ by simp only [Pi.neg_apply]; linarith [hc n hn]⟩
  have h := coe_superadditiveSeqLim_eq_iSup hbdd_neg
  rw [superadditiveSeqLim_neg, EReal.coe_neg] at h
  have h_rhs : (⨆ n : {n : ℕ // 1 ≤ n}, ((-u) n.1 : EReal) / (n.1 : EReal)) =
      -⨅ n : {n : ℕ // 1 ≤ n}, (u n.1 : EReal) / (n.1 : EReal) := by
    simp_rw [Pi.neg_apply, EReal.coe_neg, ereal_neg_div_natCast]; exact ereal_iSup_neg _
  rwa [h_rhs, neg_inj] at h

/-- **Unconditional Fekete's Superadditive Lemma in `EReal`**: for every positive-horizon
superadditive sequence `u : ℕ → ℝ`, `(u n : EReal) / (n : EReal)` converges in `EReal` to
`⨆ n : {n : ℕ // 1 ≤ n}, (u n.1 : EReal) / (n.1 : EReal)`. -/
theorem IsSuperadditiveSeq.tendsto_ereal_div_iSup {u : ℕ → ℝ} (hu : IsSuperadditiveSeq u) :
    Tendsto (fun n : ℕ ↦ (u n : EReal) / (n : EReal)) atTop
      (𝓝 (⨆ n : {n : ℕ // 1 ≤ n}, (u n.1 : EReal) / (n.1 : EReal))) := by
  by_cases hbdd : BddAbove ((fun n : ℕ ↦ u n / (n : ℝ)) '' Set.Ici 1)
  · rw [← coe_superadditiveSeqLim_eq_iSup hbdd]
    exact (EReal.tendsto_coe.mpr (hu.tendsto_div_superadditiveSeqLim hbdd)).congr fun n ↦
      ereal_coe_div_natCast (u n) n
  · have htop : (⨆ n : {n : ℕ // 1 ≤ n}, (u n.1 : EReal) / (n.1 : EReal)) = ⊤ := by
      rw [EReal.eq_top_iff_forall_lt]; intro y
      obtain ⟨n, hn, hyn⟩ : ∃ n : ℕ, 1 ≤ n ∧ y < u n / (n : ℝ) := by
        by_contra! hle; exact hbdd ⟨y, by rintro _ ⟨n, hn, rfl⟩; exact hle n hn⟩
      refine (EReal.coe_lt_coe_iff.mpr hyn).trans_le ?_
      rw [ereal_coe_div_natCast]
      exact le_iSup (fun k : {k : ℕ // 1 ≤ k} ↦ (u k.1 : EReal) / (k.1 : EReal)) ⟨n, hn⟩
    rw [htop]
    exact (EReal.tendsto_coe_nhds_top_iff.mpr
      (hu.tendsto_div_atTop_of_not_bddAbove hbdd)).congr fun n ↦ ereal_coe_div_natCast (u n) n

/-- **Unconditional Fekete's Subadditive Lemma in `EReal`**: for every positive-horizon subadditive
sequence `u : ℕ → ℝ`, `(u n : EReal) / (n : EReal)` converges in `EReal` to
`⨅ n : {n : ℕ // 1 ≤ n}, (u n.1 : EReal) / (n.1 : EReal)`. -/
theorem IsSubadditiveSeq.tendsto_ereal_div_iInf {u : ℕ → ℝ} (hu : IsSubadditiveSeq u) :
    Tendsto (fun n : ℕ ↦ (u n : EReal) / (n : EReal)) atTop
      (𝓝 (⨅ n : {n : ℕ // 1 ≤ n}, (u n.1 : EReal) / (n.1 : EReal))) := by
  have ht := (isSuperadditiveSeq_neg_iff.mpr hu).tendsto_ereal_div_iSup.neg
  have hrhs : -(⨆ n : {n : ℕ // 1 ≤ n}, ((-u) n.1 : EReal) / (n.1 : EReal)) =
      ⨅ n : {n : ℕ // 1 ≤ n}, (u n.1 : EReal) / (n.1 : EReal) := by
    simp_rw [Pi.neg_apply, EReal.coe_neg, ereal_neg_div_natCast, ereal_iSup_neg, neg_neg]
  rw [hrhs] at ht
  exact ht.congr fun n ↦ by simp [ereal_neg_div_natCast]

/-- **Extended-Real Fekete Superadditive Lemma**: if `U : ℕ → EReal` avoids `⊥` on `n ≥ 1` and
satisfies `U m + U n ≤ U (m + n)` for all `m, n ≥ 1`, then `U n / n` converges in `EReal` to
`⨆ n : {n : ℕ // 1 ≤ n}, U n.1 / (n.1 : EReal)`. -/
theorem tendsto_ereal_div_iSup_of_superadditive {U : ℕ → EReal}
    (hne_bot : ∀ ⦃n : ℕ⦄, 1 ≤ n → U n ≠ ⊥)
    (hsup : ∀ ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n → U m + U n ≤ U (m + n)) :
    Tendsto (fun n : ℕ ↦ U n / (n : EReal)) atTop
      (𝓝 (⨆ n : {n : ℕ // 1 ≤ n}, U n.1 / (n.1 : EReal))) := by
  by_cases hex_top : ∃ k : ℕ, 1 ≤ k ∧ U k = ⊤
  · obtain ⟨k, hk1, hUk⟩ := hex_top
    have hk_pos : (0 : EReal) < (k : EReal) := by exact_mod_cast hk1
    have hsup_top : (⨆ n : {n : ℕ // 1 ≤ n}, U n.1 / (n.1 : EReal)) = ⊤ :=
      top_unique <| (by
        rw [hUk, EReal.top_div_of_pos_ne_top hk_pos (EReal.coe_ne_top k)] :
          (⊤ : EReal) ≤ U k / (k : EReal)).trans
        (le_iSup (fun n : {n : ℕ // 1 ≤ n} ↦ U n.1 / (n.1 : EReal)) ⟨k, hk1⟩)
    rw [hsup_top]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    have hd1 : 1 ≤ n - k := by omega
    have hUn_top : U n = ⊤ := by
      have hstep := hsup hk1 hd1
      rw [hUk, EReal.top_add_of_ne_bot (hne_bot hd1), show k + (n - k) = n by omega,
        top_le_iff] at hstep
      exact hstep
    have hn_pos : (0 : EReal) < (n : EReal) := by exact_mod_cast (by omega : 0 < n)
    rw [hUn_top, EReal.top_div_of_pos_ne_top hn_pos (EReal.coe_ne_top n)]
  · push Not at hex_top
    let u : ℕ → ℝ := fun n ↦ (U n).toReal
    have hcoe : ∀ ⦃n : ℕ⦄, 1 ≤ n → (u n : EReal) = U n :=
      fun n hn ↦ EReal.coe_toReal (hex_top n hn) (hne_bot hn)
    have hu : IsSuperadditiveSeq u := fun m n hm hn ↦ by
      rw [← EReal.coe_le_coe_iff, EReal.coe_add, hcoe hm, hcoe hn, hcoe (by omega)]
      exact hsup hm hn
    rw [show (⨆ n : {n : ℕ // 1 ≤ n}, U n.1 / (n.1 : EReal)) =
        ⨆ n : {n : ℕ // 1 ≤ n}, (u n.1 : EReal) / (n.1 : EReal) from
      iSup_congr fun n ↦ by rw [hcoe n.2]]
    refine hu.tendsto_ereal_div_iSup.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn; rw [hcoe hn]

/-- **Extended-Real Fekete Subadditive Lemma**: if `U : ℕ → EReal` avoids `⊤` on `n ≥ 1` and
satisfies `U (m + n) ≤ U m + U n` for all `m, n ≥ 1`, then `U n / n` converges in `EReal` to
`⨅ n : {n : ℕ // 1 ≤ n}, U n.1 / (n.1 : EReal)`. -/
theorem tendsto_ereal_div_iInf_of_subadditive {U : ℕ → EReal}
    (hne_top : ∀ ⦃n : ℕ⦄, 1 ≤ n → U n ≠ ⊤)
    (hsub : ∀ ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n → U (m + n) ≤ U m + U n) :
    Tendsto (fun n : ℕ ↦ U n / (n : EReal)) atTop
      (𝓝 (⨅ n : {n : ℕ // 1 ≤ n}, U n.1 / (n.1 : EReal))) := by
  have hneg_bot : ∀ ⦃n : ℕ⦄, 1 ≤ n → -U n ≠ ⊥ := fun n hn h ↦
    hne_top hn (EReal.neg_eq_bot_iff.mp h)
  have hneg_sup : ∀ ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n → (-U m) + (-U n) ≤ -U (m + n) := fun m n hm hn ↦ by
    rw [← ereal_neg_add_of_ne_top (hne_top hm) (hne_top hn)]
    exact EReal.neg_le_neg_iff.mpr (hsub hm hn)
  have ht := (tendsto_ereal_div_iSup_of_superadditive hneg_bot hneg_sup).neg
  have hrhs : -(⨆ n : {n : ℕ // 1 ≤ n}, (-U n.1) / (n.1 : EReal)) =
      ⨅ n : {n : ℕ // 1 ≤ n}, U n.1 / (n.1 : EReal) := by
    simp_rw [ereal_neg_div_natCast, ereal_iSup_neg, neg_neg]
  rw [hrhs] at ht
  exact ht.congr fun n ↦ by rw [ereal_neg_div_natCast, neg_neg]

end FeketeLemmas

section DeterministicArrayBounds

/-- Liggett's zero-anchored superadditivity condition on a two-index array `x : ℕ → ℕ → ℝ`:
`x 0 0 = 0` and `x 0 m + x m n ≤ x 0 n` for all `m ≤ n`. -/
@[expose] def IsZeroSuperadditiveArray (x : ℕ → ℕ → ℝ) : Prop :=
  x 0 0 = 0 ∧ ∀ ⦃m n : ℕ⦄, m ≤ n → x 0 m + x m n ≤ x 0 n

lemma isZeroSuperadditiveArray_def (x : ℕ → ℕ → ℝ) :
    IsZeroSuperadditiveArray x = (x 0 0 = 0 ∧ ∀ ⦃m n : ℕ⦄, m ≤ n → x 0 m + x m n ≤ x 0 n) := rfl

@[grind =]
lemma isZeroSuperadditiveArray_iff {x : ℕ → ℕ → ℝ} :
    IsZeroSuperadditiveArray x ↔ x 0 0 = 0 ∧ ∀ ⦃m n : ℕ⦄, m ≤ n → x 0 m + x m n ≤ x 0 n :=
  Iff.rfl

/-- Liggett's zero-anchored subadditivity condition on a two-index array `x : ℕ → ℕ → ℝ`:
`x 0 0 = 0` and `x 0 n ≤ x 0 m + x m n` for all `m ≤ n`. -/
@[expose] def IsZeroSubadditiveArray (x : ℕ → ℕ → ℝ) : Prop :=
  x 0 0 = 0 ∧ ∀ ⦃m n : ℕ⦄, m ≤ n → x 0 n ≤ x 0 m + x m n

lemma isZeroSubadditiveArray_def (x : ℕ → ℕ → ℝ) :
    IsZeroSubadditiveArray x = (x 0 0 = 0 ∧ ∀ ⦃m n : ℕ⦄, m ≤ n → x 0 n ≤ x 0 m + x m n) := rfl

@[grind =]
lemma isZeroSubadditiveArray_iff {x : ℕ → ℕ → ℝ} :
    IsZeroSubadditiveArray x ↔ x 0 0 = 0 ∧ ∀ ⦃m n : ℕ⦄, m ≤ n → x 0 n ≤ x 0 m + x m n :=
  Iff.rfl

lemma isZeroSubadditiveArray_neg_iff {x : ℕ → ℕ → ℝ} :
    IsZeroSubadditiveArray (-x) ↔ IsZeroSuperadditiveArray x := by
  simp only [isZeroSubadditiveArray_iff, isZeroSuperadditiveArray_iff, Pi.neg_apply, neg_eq_zero]
  exact and_congr_right' (forall₂_congr fun _ _ ↦ forall_congr' fun _ ↦
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)

lemma isZeroSuperadditiveArray_neg_iff {x : ℕ → ℕ → ℝ} :
    IsZeroSuperadditiveArray (-x) ↔ IsZeroSubadditiveArray x := by
  rw [← isZeroSubadditiveArray_neg_iff, neg_neg]

/-- For a zero-superadditive array `x`, the sum of `q` consecutive `k`-blocks is at most
`x 0 (q * k)`. -/
theorem superadditive_sum_blocks_le {x : ℕ → ℕ → ℝ} (h0 : x 0 0 = 0)
    (hsup : ∀ ⦃m n : ℕ⦄, m ≤ n → x 0 m + x m n ≤ x 0 n) (k q : ℕ) :
    ∑ r ∈ range q, x (r * k) ((r + 1) * k) ≤ x 0 (q * k) := by
  induction q with
  | zero => simp [h0]
  | succ q ih => rw [sum_range_succ]; linarith [hsup (Nat.mul_le_mul_right k (Nat.le_succ q))]

/-- Subtracting unit-step negative parts over `[m, m + r)` lower-bounds `x 0 (m + r)`. -/
theorem superadditive_sub_sum_negPart_le {x : ℕ → ℕ → ℝ}
    (hsup : ∀ ⦃m n : ℕ⦄, m ≤ n → x 0 m + x m n ≤ x 0 n) (m r : ℕ) :
    x 0 m - ∑ i ∈ Ico m (m + r), max (-x i (i + 1)) 0 ≤ x 0 (m + r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, sum_Ico_succ_top (Nat.le_add_right m r)]
    linarith [hsup (Nat.le_succ (m + r)), le_max_left (-x (m + r) (m + r + 1)) 0]

/-- Fixed-scale superadditive block decomposition lower bound: `n / k` blocks of length `k` minus
unit-step negative parts over the remainder `[n / k * k, n)`. -/
theorem superadditive_block_decomp_le {x : ℕ → ℕ → ℝ} (h0 : x 0 0 = 0)
    (hsup : ∀ ⦃m n : ℕ⦄, m ≤ n → x 0 m + x m n ≤ x 0 n) (k n : ℕ) :
    ∑ r ∈ range (n / k), x (r * k) ((r + 1) * k) -
      ∑ i ∈ Ico (n / k * k) n, max (-x i (i + 1)) 0 ≤ x 0 n := by
  have h1 := superadditive_sum_blocks_le h0 hsup k (n / k)
  have h2 := superadditive_sub_sum_negPart_le hsup (n / k * k) (n % k)
  rw [Nat.div_add_mod' n k] at h2; linarith

/-- For a zero-subadditive array `x`, `x 0 (q * k)` is at most the sum of `q` consecutive
`k`-blocks. -/
theorem subadditive_le_sum_blocks {x : ℕ → ℕ → ℝ} (h0 : x 0 0 = 0)
    (hsub : ∀ ⦃m n : ℕ⦄, m ≤ n → x 0 n ≤ x 0 m + x m n) (k q : ℕ) :
    x 0 (q * k) ≤ ∑ r ∈ range q, x (r * k) ((r + 1) * k) := by
  have h := superadditive_sum_blocks_le (x := -x) (by simp [h0])
    (fun m n hmn ↦ by simp only [Pi.neg_apply]; linarith [hsub hmn]) k q
  simp only [Pi.neg_apply, sum_neg_distrib] at h; linarith

/-- Adding unit-step positive parts over `[m, m + r)` upper-bounds `x 0 (m + r)`. -/
theorem subadditive_le_add_sum_posPart {x : ℕ → ℕ → ℝ}
    (hsub : ∀ ⦃m n : ℕ⦄, m ≤ n → x 0 n ≤ x 0 m + x m n) (m r : ℕ) :
    x 0 (m + r) ≤ x 0 m + ∑ i ∈ Ico m (m + r), max (x i (i + 1)) 0 := by
  have h := superadditive_sub_sum_negPart_le (x := -x)
    (fun a b hab ↦ by simp only [Pi.neg_apply]; linarith [hsub hab]) m r
  simp only [Pi.neg_apply, neg_neg] at h; linarith

/-- Fixed-scale subadditive block decomposition upper bound: `n / k` blocks of length `k` plus
unit-step positive parts over the remainder `[n / k * k, n)`. -/
theorem subadditive_block_decomp_ge {x : ℕ → ℕ → ℝ} (h0 : x 0 0 = 0)
    (hsub : ∀ ⦃m n : ℕ⦄, m ≤ n → x 0 n ≤ x 0 m + x m n) (k n : ℕ) :
    x 0 n ≤ ∑ r ∈ range (n / k), x (r * k) ((r + 1) * k) +
      ∑ i ∈ Ico (n / k * k) n, max (x i (i + 1)) 0 := by
  have h := superadditive_block_decomp_le (x := -x) (by simp [h0])
    (fun a b hab ↦ by simp only [Pi.neg_apply]; linarith [hsub hab]) k n
  simp only [Pi.neg_apply, sum_neg_distrib, neg_neg] at h; linarith

/-- Scale-`k` superadditive block-decomposition lower-bound average at horizon `n`. -/
noncomputable def superadditiveBlockAvg (x : ℕ → ℕ → ℝ) (k n : ℕ) : ℝ :=
  ((∑ r ∈ range (n / k), x (r * k) ((r + 1) * k)) -
    ∑ i ∈ Ico (n / k * k) n, max (-x i (i + 1)) 0) / (n : ℝ)

lemma superadditiveBlockAvg_def (x : ℕ → ℕ → ℝ) (k n : ℕ) :
    superadditiveBlockAvg x k n =
      ((∑ r ∈ range (n / k), x (r * k) ((r + 1) * k)) -
        ∑ i ∈ Ico (n / k * k) n, max (-x i (i + 1)) 0) / (n : ℝ) := by
  rw [superadditiveBlockAvg]

@[simp, grind =]
lemma superadditiveBlockAvg_zero (x : ℕ → ℕ → ℝ) (k : ℕ) :
    superadditiveBlockAvg x k 0 = 0 := by simp [superadditiveBlockAvg]

/-- `superadditiveBlockAvg x k n` lower-bounds `x 0 n / n` on zero-superadditive arrays. -/
theorem superadditiveBlockAvg_le_div {x : ℕ → ℕ → ℝ} (h0 : x 0 0 = 0)
    (hsup : ∀ ⦃m n : ℕ⦄, m ≤ n → x 0 m + x m n ≤ x 0 n) (k n : ℕ) :
    superadditiveBlockAvg x k n ≤ x 0 n / (n : ℝ) :=
  div_le_div_of_nonneg_right (superadditive_block_decomp_le h0 hsup k n) (Nat.cast_nonneg n)

/-- Scale-`k` subadditive block-decomposition upper-bound average at horizon `n`. -/
noncomputable def subadditiveBlockAvg (x : ℕ → ℕ → ℝ) (k n : ℕ) : ℝ :=
  ((∑ r ∈ range (n / k), x (r * k) ((r + 1) * k)) +
    ∑ i ∈ Ico (n / k * k) n, max (x i (i + 1)) 0) / (n : ℝ)

lemma subadditiveBlockAvg_def (x : ℕ → ℕ → ℝ) (k n : ℕ) :
    subadditiveBlockAvg x k n =
      ((∑ r ∈ range (n / k), x (r * k) ((r + 1) * k)) +
        ∑ i ∈ Ico (n / k * k) n, max (x i (i + 1)) 0) / (n : ℝ) := by
  rw [subadditiveBlockAvg]

@[simp, grind =]
lemma subadditiveBlockAvg_zero (x : ℕ → ℕ → ℝ) (k : ℕ) :
    subadditiveBlockAvg x k 0 = 0 := by simp [subadditiveBlockAvg]

@[simp]
lemma subadditiveBlockAvg_neg (x : ℕ → ℕ → ℝ) (k n : ℕ) :
    subadditiveBlockAvg (-x) k n = -superadditiveBlockAvg x k n := by
  simp only [subadditiveBlockAvg_def, superadditiveBlockAvg_def, Pi.neg_apply, sum_neg_distrib]
  ring

/-- `x 0 n / n` is bounded above by `subadditiveBlockAvg x k n` for every zero-subadditive array
`x`. -/
theorem div_le_subadditiveBlockAvg {x : ℕ → ℕ → ℝ} (h0 : x 0 0 = 0)
    (hsub : ∀ ⦃m n : ℕ⦄, m ≤ n → x 0 n ≤ x 0 m + x m n) (k n : ℕ) :
    x 0 n / (n : ℝ) ≤ subadditiveBlockAvg x k n :=
  div_le_div_of_nonneg_right (subadditive_block_decomp_ge h0 hsub k n) (Nat.cast_nonneg n)

end DeterministicArrayBounds

section GreedyTiling

/-- The unit-step defect `max (-x m (m + 1)) 0 + B` at index `m` in Steele–Liggett greedy tiling. -/
def greedyStepDefect (x : ℕ → ℕ → ℝ) (B : ℝ) (m : ℕ) : ℝ :=
  max (-x m (m + 1)) 0 + B

lemma greedyStepDefect_def (x : ℕ → ℕ → ℝ) (B : ℝ) (m : ℕ) :
    greedyStepDefect x B m = max (-x m (m + 1)) 0 + B := by
  rw [greedyStepDefect]

@[grind =]
lemma greedyStepDefect_apply (x : ℕ → ℕ → ℝ) (B : ℝ) (m : ℕ) :
    greedyStepDefect x B m = max (-x m (m + 1)) 0 + B := by
  rw [greedyStepDefect]

lemma greedyStepDefect_nonneg (x : ℕ → ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B) (m : ℕ) :
    0 ≤ greedyStepDefect x B m := by
  rw [greedyStepDefect_def]; linarith [le_max_right (-x m (m + 1)) 0]

lemma sub_greedyStepDefect_le (x : ℕ → ℕ → ℝ) {B z : ℝ} (hzB : z ≤ B) (m : ℕ) :
    z - greedyStepDefect x B m ≤ x m (m + 1) := by
  rw [greedyStepDefect_def]; linarith [le_max_left (-x m (m + 1)) 0]

/-- Lookahead-`N` greedy penalty at `m`: `greedyStepDefect x B m` when `x m (m + k) < k * z` for
all `k ∈ [1, N]`, and `0` otherwise. -/
noncomputable def greedyStepPenalty (x : ℕ → ℕ → ℝ) (B z : ℝ) (N m : ℕ) : ℝ := by
  classical exact if ∀ k ∈ Icc 1 N, x m (m + k) < (k : ℝ) * z then greedyStepDefect x B m else 0

lemma greedyStepPenalty_def (x : ℕ → ℕ → ℝ) (B z : ℝ) (N m : ℕ)
    [Decidable (∀ k ∈ Icc 1 N, x m (m + k) < (k : ℝ) * z)] :
    greedyStepPenalty x B z N m =
      if ∀ k ∈ Icc 1 N, x m (m + k) < (k : ℝ) * z then greedyStepDefect x B m else 0 := by
  classical dsimp only [greedyStepPenalty]; convert rfl

lemma greedyStepPenalty_nonneg (x : ℕ → ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B) (z : ℝ) (N m : ℕ) :
    0 ≤ greedyStepPenalty x B z N m := by
  classical rw [greedyStepPenalty_def]
  split_ifs <;> [exact greedyStepDefect_nonneg x hB m; exact le_rfl]

lemma greedyStepPenalty_le_defect (x : ℕ → ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B) (z : ℝ) (N m : ℕ) :
    greedyStepPenalty x B z N m ≤ greedyStepDefect x B m := by
  classical rw [greedyStepPenalty_def]
  split_ifs <;> [exact le_rfl; exact greedyStepDefect_nonneg x hB m]

lemma greedyStepPenalty_of_forall_lt {x : ℕ → ℕ → ℝ} {B z : ℝ} {N m : ℕ}
    (hbad : ∀ k ∈ Icc 1 N, x m (m + k) < (k : ℝ) * z) :
    greedyStepPenalty x B z N m = greedyStepDefect x B m := by
  classical rw [greedyStepPenalty_def, ite_eq_left_iff]; exact fun h ↦ (h hbad).elim

lemma greedyStepPenalty_eq_zero_of_exists_ge {x : ℕ → ℕ → ℝ} {B z : ℝ} {N m : ℕ}
    (hgood : ∃ k ∈ Icc 1 N, (k : ℝ) * z ≤ x m (m + k)) :
    greedyStepPenalty x B z N m = 0 := by
  classical rw [greedyStepPenalty_def, ite_eq_right_iff]
  intro h; rcases hgood with ⟨k, hk, hge⟩; exact (not_lt_of_ge hge (h k hk)).elim

private lemma sum_Ico_mono {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) (c : ℕ) {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Ico b c, f j ≤ ∑ j ∈ Ico a c, f j :=
  sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left hab) fun j _ _ ↦ hf j

private lemma superadditive_greedy_lower_bound_aux {x : ℕ → ℕ → ℝ}
    (hsup : ∀ ⦃m n : ℕ⦄, m ≤ n → x 0 m + x m n ≤ x 0 n)
    {B z : ℝ} (hB : 0 ≤ B) (hzB : z ≤ B) (N : ℕ) :
    ∀ d m n : ℕ, n - m = d → m ≤ n →
      x 0 m + ((n - m : ℕ) : ℝ) * z - ∑ j ∈ Ico m n, greedyStepPenalty x B z N j -
        ∑ j ∈ Ico (max m (n - N)) n, greedyStepDefect x B j ≤ x 0 n := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro m n hd hmn
    by_cases hdN : d ≤ N
    · rw [show max m (n - N) = m from max_eq_left (by omega)]
      have h_pen := sum_nonneg fun j (_ : j ∈ Ico m n) ↦ greedyStepPenalty_nonneg x hB z N j
      have h_def : ∑ j ∈ Ico m n, max (-x j (j + 1)) 0 ≤
          ∑ j ∈ Ico m n, greedyStepDefect x B j - ((n - m : ℕ) : ℝ) * z := by
        rw [show ((n - m : ℕ) : ℝ) * z = ∑ _j ∈ Ico m n, z by simp, ← sum_sub_distrib]
        exact sum_le_sum fun j _ ↦ by rw [greedyStepDefect_def]; linarith
      have h_step := superadditive_sub_sum_negPart_le hsup m (n - m)
      rw [show m + (n - m) = n by omega] at h_step; linarith
    · push Not at hdN
      by_cases h_good : ∃ k ∈ Icc 1 N, (k : ℝ) * z ≤ x m (m + k)
      · rcases h_good with ⟨k, hk_mem, hk_ge⟩; rw [mem_Icc] at hk_mem
        have h_ih := ih (n - (m + k)) (by omega) (m + k) n rfl (by omega)
        have h_sp := sum_Ico_mono (greedyStepPenalty_nonneg x hB z N) n (Nat.le_add_right m k)
        have h_sd := sum_Ico_mono (greedyStepDefect_nonneg x hB) n
          (max_le_max_right (n - N) (Nat.le_add_right m k))
        have h_cast : ((n - m : ℕ) : ℝ) * z = (k : ℝ) * z + ((n - (m + k) : ℕ) : ℝ) * z := by
          rw [show n - m = k + (n - (m + k)) by omega, Nat.cast_add, add_mul]
        linarith [hsup (Nat.le_add_right m k)]
      · push Not at h_good
        have h_ih := ih (n - (m + 1)) (by omega) (m + 1) n rfl (by omega)
        rw [max_eq_right (by omega : m + 1 ≤ n - N),
          ← max_eq_right (by omega : m ≤ n - N)] at h_ih
        have h_split := sum_Ico_consecutive (greedyStepPenalty x B z N) (Nat.le_succ m)
          (by omega : m + 1 ≤ n)
        rw [Nat.Ico_succ_singleton, sum_singleton] at h_split
        have h_cast : ((n - m : ℕ) : ℝ) * z = z + ((n - (m + 1) : ℕ) : ℝ) * z := by
          rw [show n - m = 1 + (n - (m + 1)) by omega, Nat.cast_add, Nat.cast_one, add_mul,
            one_mul]
        have h_step : x 0 m + z - greedyStepPenalty x B z N m ≤ x 0 (m + 1) := by
          rw [greedyStepPenalty_of_forall_lt (B := B) h_good]
          linarith [sub_greedyStepDefect_le x hzB m, hsup (Nat.le_succ m)]
        linarith

/-- **Steele–Liggett greedy tiling lower bound (superadditive form)**: for any zero-superadditive
array `x`, `0 ≤ B`, `z ≤ B`, lookahead `N`, and horizon `n`, `x 0 n` is bounded below by `n * z`
minus the lookahead-`N` greedy penalties over `[0, n)` and boundary defects over `[n - N, n)`. -/
theorem superadditive_greedy_lower_bound {x : ℕ → ℕ → ℝ} (h0 : x 0 0 = 0)
    (hsup : ∀ ⦃m n : ℕ⦄, m ≤ n → x 0 m + x m n ≤ x 0 n)
    {B z : ℝ} (hB : 0 ≤ B) (hzB : z ≤ B) (N n : ℕ) :
    (n : ℝ) * z - ∑ j ∈ range n, greedyStepPenalty x B z N j -
      ∑ j ∈ Ico (n - N) n, greedyStepDefect x B j ≤ x 0 n := by
  simpa [h0, Nat.Ico_zero_eq_range] using
    superadditive_greedy_lower_bound_aux hsup hB hzB N n 0 n (Nat.sub_zero n) (Nat.zero_le n)

/-- **Steele–Liggett greedy tiling upper bound (subadditive form)**: for any zero-subadditive
array `x`, `0 ≤ B`, `-B ≤ w`, lookahead `N`, and horizon `n`, `x 0 n` is bounded above by `n * w`
plus the negated-array greedy penalties over `[0, n)` and boundary defects over `[n - N, n)`. -/
theorem subadditive_greedy_upper_bound {x : ℕ → ℕ → ℝ} (h0 : x 0 0 = 0)
    (hsub : ∀ ⦃m n : ℕ⦄, m ≤ n → x 0 n ≤ x 0 m + x m n)
    {B w : ℝ} (hB : 0 ≤ B) (hwB : -B ≤ w) (N n : ℕ) :
    x 0 n ≤ (n : ℝ) * w + ∑ j ∈ range n, greedyStepPenalty (-x) B (-w) N j +
      ∑ j ∈ Ico (n - N) n, greedyStepDefect (-x) B j := by
  have h := superadditive_greedy_lower_bound (x := -x) (z := -w) (by simp [h0])
    (fun m n hmn ↦ by simp only [Pi.neg_apply]; linarith [hsub hmn]) hB (by linarith) N n
  simp only [Pi.neg_apply] at h; linarith

/-- Measurability of `ω ↦ greedyStepDefect (fun a b ↦ X a b ω) B m` for a measurable array `X`. -/
theorem measurable_greedyStepDefect_process {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → ℕ → Ω → ℝ}
    (hX : ∀ ⦃m n : ℕ⦄, m ≤ n → Measurable (X m n)) (B : ℝ) (m : ℕ) :
    Measurable (fun ω ↦ greedyStepDefect (fun a b ↦ X a b ω) B m) :=
  ((hX (Nat.le_succ m)).neg.max measurable_const).add measurable_const

/-- Measurability of `ω ↦ greedyStepPenalty (fun a b ↦ X a b ω) B (z ω) N m`. -/
theorem measurable_greedyStepPenalty_process {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → ℕ → Ω → ℝ}
    (hX : ∀ ⦃m n : ℕ⦄, m ≤ n → Measurable (X m n)) (B : ℝ) {z : Ω → ℝ} (hz : Measurable z)
    (N m : ℕ) : Measurable (fun ω ↦ greedyStepPenalty (fun a b ↦ X a b ω) B (z ω) N m) := by
  classical
  let S : Set Ω := ⋂ k ∈ Icc 1 N, {ω | X m (m + k) ω < (k : ℝ) * z ω}
  have hS : MeasurableSet S := MeasurableSet.biInter (Icc 1 N).countable_toSet fun k _ ↦
    measurableSet_lt (hX (Nat.le_add_right m k)) (measurable_const.mul hz)
  rw [show (fun ω ↦ greedyStepPenalty (fun a b ↦ X a b ω) B (z ω) N m) =
      S.piecewise (fun ω ↦ greedyStepDefect (fun a b ↦ X a b ω) B m) (fun _ ↦ 0) by
    ext ω; rw [greedyStepPenalty_def]; by_cases _hω : ω ∈ S <;> simp [S, Set.piecewise]]
  exact Measurable.piecewise hS (measurable_greedyStepDefect_process hX B m) measurable_const

end GreedyTiling

section UpperGrowthRate

/-- Asymptotic upper growth rate `limsup_{k → ∞} (u k : EReal) / (k : EReal)` of `u : ℕ → ℝ`. -/
noncomputable def upperGrowthRate (u : ℕ → ℝ) : EReal :=
  limsup (fun k : ℕ ↦ (u k : EReal) / (k : EReal)) atTop

lemma upperGrowthRate_def (u : ℕ → ℝ) :
    upperGrowthRate u = limsup (fun k : ℕ ↦ (u k : EReal) / (k : EReal)) atTop := by
  rw [upperGrowthRate]

/-- `upperGrowthRate : (ℕ → ℝ) → EReal` is measurable on product space `ℕ → ℝ`. -/
theorem measurable_upperGrowthRate : Measurable upperGrowthRate := by
  refine Measurable.limsup fun k ↦ ?_
  simp_rw [← ereal_coe_div_natCast]
  exact measurable_coe_real_ereal.comp ((measurable_pi_apply k).div measurable_const)

/-- Shift monotonicity of `upperGrowthRate`: if `x₀ + u k ≤ v (m + k)` for all `k : ℕ`, then
`upperGrowthRate u ≤ upperGrowthRate v`. -/
theorem upperGrowthRate_shift_le {u v : ℕ → ℝ} {x₀ : ℝ} {m : ℕ}
    (h : ∀ k : ℕ, x₀ + u k ≤ v (m + k)) : upperGrowthRate u ≤ upperGrowthRate v := by
  rw [upperGrowthRate_def, upperGrowthRate_def, limsup_le_iff]; intro y hy
  obtain ⟨r, hr_low, hr_high⟩ := EReal.exists_between_coe_real hy
  obtain ⟨s, hs_low, hs_high⟩ := EReal.exists_between_coe_real hr_high
  have hrs : r < s := EReal.coe_lt_coe_iff.mp hs_low
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hr_low)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (|m * r - x₀| / (s - r))
  filter_upwards [Ici_mem_atTop (max (max N₀ N₁) 1)] with k hk
  obtain ⟨hN₀k, hN₁k, hk1⟩ : N₀ ≤ k ∧ N₁ ≤ k ∧ 1 ≤ k := by simpa [max_le_iff] using hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hu_le : u k ≤ (k : ℝ) * r + ((m : ℝ) * r - x₀) := by
    have hv_ereal := hN₀ (m + k) (by omega)
    rw [← ereal_coe_div_natCast, EReal.coe_lt_coe_iff,
      div_lt_iff₀ (Nat.cast_pos.mpr (by omega : 0 < m + k))] at hv_ereal
    have hstep := h k; push_cast at hv_ereal; linarith
  have h_rem_lt : ((m : ℝ) * r - x₀) / k < s - r := (div_lt_iff₀ hk_pos).mpr <|
    (le_abs_self _).trans_lt <| by
      linarith [(div_lt_iff₀ (sub_pos.mpr hrs)).mp (hN₁.trans_le (Nat.cast_le.mpr hN₁k))]
  have h_div := div_le_div_of_nonneg_right hu_le hk_pos.le
  rw [add_div, mul_div_cancel_left₀ r hk_pos.ne'] at h_div
  rw [← ereal_coe_div_natCast]
  exact (EReal.coe_lt_coe_iff.mpr (by linarith)).trans hs_high

/-- Clamped real upper growth rate `(max (min (upperGrowthRate u) M) (-M)).toReal - ε`. -/
noncomputable def clampedUpperRate (M ε : ℝ) (u : ℕ → ℝ) : ℝ :=
  (max (min (upperGrowthRate u) (M : EReal)) ((-M : ℝ) : EReal)).toReal - ε

lemma clampedUpperRate_def (M ε : ℝ) (u : ℕ → ℝ) :
    clampedUpperRate M ε u =
      (max (min (upperGrowthRate u) (M : EReal)) ((-M : ℝ) : EReal)).toReal - ε := by
  rw [clampedUpperRate]

lemma clampedUpperRate_sub (M ε : ℝ) (u : ℕ → ℝ) :
    clampedUpperRate M ε u = clampedUpperRate M 0 u - ε := by simp [clampedUpperRate]

/-- `clampedUpperRate M ε : (ℕ → ℝ) → ℝ` is measurable for all `M, ε : ℝ`. -/
theorem measurable_clampedUpperRate (M ε : ℝ) : Measurable (clampedUpperRate M ε) :=
  ((measurable_upperGrowthRate.min measurable_const).max measurable_const).ereal_toReal.sub
    measurable_const

private lemma clamp_ne_bot (M : ℝ) (u : ℕ → ℝ) :
    max (min (upperGrowthRate u) (M : EReal)) ((-M : ℝ) : EReal) ≠ ⊥ :=
  ne_bot_of_le_ne_bot (EReal.coe_ne_bot (-M)) (le_max_right _ _)

private lemma clamp_le_coe {M : ℝ} (hM : 0 ≤ M) (u : ℕ → ℝ) :
    max (min (upperGrowthRate u) (M : EReal)) ((-M : ℝ) : EReal) ≤ (M : EReal) :=
  max_le (min_le_right _ _) (EReal.coe_le_coe_iff.mpr (by linarith))

private lemma clamp_ne_top {M : ℝ} (hM : 0 ≤ M) (u : ℕ → ℝ) :
    max (min (upperGrowthRate u) (M : EReal)) ((-M : ℝ) : EReal) ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.coe_ne_top M) (clamp_le_coe hM u)

lemma clampedUpperRate_le {M : ℝ} (hM : 0 ≤ M) (ε : ℝ) (u : ℕ → ℝ) :
    clampedUpperRate M ε u ≤ M - ε :=
  sub_le_sub_right (by
    simpa using EReal.toReal_le_toReal (clamp_le_coe hM u) (clamp_ne_bot M u)
      (EReal.coe_ne_top M)) ε

lemma neg_sub_le_clampedUpperRate {M : ℝ} (hM : 0 ≤ M) (ε : ℝ) (u : ℕ → ℝ) :
    -M - ε ≤ clampedUpperRate M ε u :=
  sub_le_sub_right (by
    simpa using EReal.toReal_le_toReal (le_max_right _ _) (EReal.coe_ne_bot (-M))
      (clamp_ne_top hM u)) ε

lemma abs_clampedUpperRate_le {M : ℝ} (hM : 0 ≤ M) (ε : ℝ) (u : ℕ → ℝ) :
    |clampedUpperRate M ε u| ≤ M + |ε| :=
  abs_le.mpr ⟨by linarith [neg_sub_le_clampedUpperRate hM ε u, le_abs_self ε],
    by linarith [clampedUpperRate_le hM ε u, neg_le_abs ε]⟩

lemma le_clampedUpperRate_zero {M γ : ℝ} (hM : 0 ≤ M) (hγM : γ ≤ M) {u : ℕ → ℝ}
    (hγ : (γ : EReal) ≤ upperGrowthRate u) : γ ≤ clampedUpperRate M 0 u := by
  have h : (γ : EReal) ≤ max (min (upperGrowthRate u) (M : EReal)) ((-M : ℝ) : EReal) :=
    le_max_of_le_left (le_min hγ (EReal.coe_le_coe_iff.mpr hγM))
  simpa [clampedUpperRate] using EReal.toReal_le_toReal h (EReal.coe_ne_bot γ) (clamp_ne_top hM u)

lemma clampedUpperRate_mono {M ε : ℝ} (hM : 0 ≤ M) {u v : ℕ → ℝ}
    (h : upperGrowthRate u ≤ upperGrowthRate v) :
    clampedUpperRate M ε u ≤ clampedUpperRate M ε v :=
  sub_le_sub_right (EReal.toReal_le_toReal (max_le_max_right _ (min_le_min_right _ h))
    (clamp_ne_bot M u) (clamp_ne_top hM v)) ε

/-- If `0 ≤ M`, `γ < M`, and `clampedUpperRate M 0 u = γ`, then `upperGrowthRate u ≤ γ`. -/
theorem upperGrowthRate_le_of_clampedUpperRate_zero_eq {M γ : ℝ} (hM : 0 ≤ M) (hγM : γ < M)
    {u : ℕ → ℝ} (h_eq : clampedUpperRate M 0 u = γ) : upperGrowthRate u ≤ (γ : EReal) := by
  let E := max (min (upperGrowthRate u) (M : EReal)) ((-M : ℝ) : EReal)
  have hE_eq : E = (γ : EReal) := by
    rw [← show E.toReal = γ by simpa [clampedUpperRate, E] using h_eq,
      EReal.coe_toReal (clamp_ne_top hM u) (clamp_ne_bot M u)]
  by_contra! h_gt
  exact lt_irrefl _
    ((lt_min h_gt (EReal.coe_lt_coe_iff.mpr hγM)).trans_le (hE_eq ▸ le_max_left _ _))

/-- If `(-M : EReal) ≤ upperGrowthRate u`, `0 ≤ M`, and `0 < ε`, then there exists `k ≥ 1` with
`k * clampedUpperRate M ε u < u k`. -/
theorem exists_gt_of_coe_neg_le_upperGrowthRate {u : ℕ → ℝ} {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε)
    (hu : ((-M : ℝ) : EReal) ≤ upperGrowthRate u) :
    ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) * clampedUpperRate M ε u < u k := by
  have h_lt : ((clampedUpperRate M ε u : ℝ) : EReal) < upperGrowthRate u := by
    have h_max : max (min (upperGrowthRate u) (M : EReal)) ((-M : ℝ) : EReal) =
        min (upperGrowthRate u) (M : EReal) :=
      max_eq_left (le_min hu (EReal.coe_le_coe_iff.mpr (by linarith)))
    rw [clampedUpperRate_def, h_max]
    exact (EReal.coe_lt_coe_iff.mpr (sub_lt_self _ hε)).trans_le
      ((EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top M) (min_le_right _ _))
        (h_max ▸ clamp_ne_bot M u)).symm ▸ min_le_left _ _)
  obtain ⟨k, hk1, hk⟩ :=
    Filter.frequently_atTop.mp (frequently_lt_of_lt_limsup (by isBoundedDefault) h_lt) 1
  rw [← ereal_coe_div_natCast, EReal.coe_lt_coe_iff, lt_div_iff₀ (Nat.cast_pos.mpr hk1)] at hk
  exact ⟨k, hk1, by linarith⟩

/-- Sequence-level lookahead-`N` greedy penalty at `0` with threshold `clampedUpperRate M ε u`. -/
noncomputable def seqGreedyPenalty (M ε : ℝ) (N : ℕ) (u : ℕ → ℝ) : ℝ :=
  greedyStepPenalty (fun _ k ↦ u k) M (clampedUpperRate M ε u) N 0

lemma seqGreedyPenalty_def (M ε : ℝ) (N : ℕ) (u : ℕ → ℝ)
    [Decidable (∀ k ∈ Icc 1 N, u k < (k : ℝ) * clampedUpperRate M ε u)] :
    seqGreedyPenalty M ε N u =
      if ∀ k ∈ Icc 1 N, u k < (k : ℝ) * clampedUpperRate M ε u then max (-u 1) 0 + M else 0 := by
  classical simp [seqGreedyPenalty, greedyStepPenalty_def, greedyStepDefect_def]

/-- `seqGreedyPenalty M ε N` is measurable on `ℕ → ℝ`. -/
theorem measurable_seqGreedyPenalty (M ε : ℝ) (N : ℕ) : Measurable (seqGreedyPenalty M ε N) :=
  measurable_greedyStepPenalty_process (fun _ k _ ↦ measurable_pi_apply k) M
    (measurable_clampedUpperRate M ε) N 0

lemma seqGreedyPenalty_nonneg {M : ℝ} (hM : 0 ≤ M) (ε : ℝ) (N : ℕ) (u : ℕ → ℝ) :
    0 ≤ seqGreedyPenalty M ε N u := greedyStepPenalty_nonneg _ hM _ N 0

lemma seqGreedyPenalty_le_add {M : ℝ} (hM : 0 ≤ M) (ε : ℝ) (N : ℕ) (u : ℕ → ℝ) :
    seqGreedyPenalty M ε N u ≤ max (-u 1) 0 + M := greedyStepPenalty_le_defect _ hM _ N 0

lemma seqGreedyPenalty_eq_zero_of_exists_ge {M ε : ℝ} {N : ℕ} {u : ℕ → ℝ}
    (hgood : ∃ k ∈ Icc 1 N, (k : ℝ) * clampedUpperRate M ε u ≤ u k) :
    seqGreedyPenalty M ε N u = 0 :=
  greedyStepPenalty_eq_zero_of_exists_ge (by simpa using hgood)

lemma greedyStepPenalty_eq_seqGreedyPenalty {x : ℕ → ℕ → ℝ} {M ε z : ℝ} {N m : ℕ}
    (hz : clampedUpperRate M ε (fun k ↦ x m (m + k)) = z) :
    greedyStepPenalty x M z N m = seqGreedyPenalty M ε N (fun k ↦ x m (m + k)) := by
  classical simp [seqGreedyPenalty_def, greedyStepPenalty_def, greedyStepDefect_def, hz]

end UpperGrowthRate

section ProcessMeasurability

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → ℕ → Ω → ℝ}

/-- Measurability of `ω ↦ upperGrowthRate (fun k ↦ X m (m + k) ω)` for a measurable array `X`. -/
theorem measurable_upperGrowthRate_process (hX : ∀ ⦃m n : ℕ⦄, m ≤ n → Measurable (X m n)) (m : ℕ) :
    Measurable (fun ω ↦ upperGrowthRate (fun k ↦ X m (m + k) ω)) :=
  measurable_upperGrowthRate.comp (measurable_pi_iff.mpr fun k ↦ hX (Nat.le_add_right m k))

/-- Measurability of `ω ↦ clampedUpperRate M ε (fun k ↦ X m (m + k) ω)`. -/
theorem measurable_clampedUpperRate_process (hX : ∀ ⦃m n : ℕ⦄, m ≤ n → Measurable (X m n))
    (M ε : ℝ) (m : ℕ) :
    Measurable (fun ω ↦ clampedUpperRate M ε (fun k ↦ X m (m + k) ω)) :=
  (measurable_clampedUpperRate M ε).comp (measurable_pi_iff.mpr fun k ↦ hX (Nat.le_add_right m k))

/-- Measurability of `ω ↦ seqGreedyPenalty M ε N (fun k ↦ X m (m + k) ω)`. -/
theorem measurable_seqGreedyPenalty_process (hX : ∀ ⦃m n : ℕ⦄, m ≤ n → Measurable (X m n))
    (M ε : ℝ) (N m : ℕ) :
    Measurable (fun ω ↦ seqGreedyPenalty M ε N (fun k ↦ X m (m + k) ω)) :=
  (measurable_seqGreedyPenalty M ε N).comp
    (measurable_pi_iff.mpr fun k ↦ hX (Nat.le_add_right m k))

/-- Measurability of `ω ↦ superadditiveBlockAvg (fun a b ↦ X a b ω) k n`. -/
theorem measurable_superadditiveBlockAvg_process (hX : ∀ ⦃m n : ℕ⦄, m ≤ n → Measurable (X m n))
    (k n : ℕ) :
    Measurable (fun ω ↦ superadditiveBlockAvg (fun a b ↦ X a b ω) k n) :=
  ((Finset.measurable_sum _ fun r _ ↦ hX (Nat.mul_le_mul_right k (Nat.le_succ r))).sub
    (Finset.measurable_sum _ fun i _ ↦ (hX (Nat.le_succ i)).neg.max measurable_const)).div
    measurable_const

end ProcessMeasurability

section ExtendedRealExpectation

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}

/-- Lebesgue integral of the positive part `Y⁺`: `∫⁻ ω, ENNReal.ofReal (Y ω) ∂μ`. -/
noncomputable def posExpectation (μ : Measure Ω) (Y : Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (Y ω) ∂μ

/-- Lebesgue integral of the negative part `Y⁻`: `∫⁻ ω, ENNReal.ofReal (-Y ω) ∂μ`. -/
noncomputable def negExpectation (μ : Measure Ω) (Y : Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (-Y ω) ∂μ

/-- Guarded extended-real expectation `(posExpectation μ Y : EReal) - (negExpectation μ Y : EReal)`,
well-defined without `⊤ - ⊤` indeterminacy whenever `posExpectation μ Y < ⊤` or
`negExpectation μ Y < ⊤`. -/
noncomputable def erealIntegral (μ : Measure Ω) (Y : Ω → ℝ) : EReal :=
  (posExpectation μ Y : EReal) - (negExpectation μ Y : EReal)

lemma posExpectation_def (μ : Measure Ω) (Y : Ω → ℝ) :
    posExpectation μ Y = ∫⁻ ω, ENNReal.ofReal (Y ω) ∂μ := by rw [posExpectation]

lemma negExpectation_def (μ : Measure Ω) (Y : Ω → ℝ) :
    negExpectation μ Y = ∫⁻ ω, ENNReal.ofReal (-Y ω) ∂μ := by rw [negExpectation]

lemma erealIntegral_def (μ : Measure Ω) (Y : Ω → ℝ) :
    erealIntegral μ Y = (posExpectation μ Y : EReal) - (negExpectation μ Y : EReal) := by
  rw [erealIntegral]

@[simp, grind =] lemma posExpectation_zero : posExpectation μ 0 = 0 := by simp [posExpectation]

@[simp, grind =] lemma negExpectation_zero : negExpectation μ 0 = 0 := by simp [negExpectation]

@[simp, grind =] lemma erealIntegral_zero : erealIntegral μ 0 = 0 := by simp [erealIntegral]

@[simp, grind =] lemma posExpectation_neg (Y : Ω → ℝ) :
    posExpectation μ (-Y) = negExpectation μ Y := by simp [posExpectation, negExpectation]

@[simp, grind =] lemma negExpectation_neg (Y : Ω → ℝ) :
    negExpectation μ (-Y) = posExpectation μ Y := by simp [negExpectation, posExpectation]

lemma posExpectation_congr_ae {Y Z : Ω → ℝ} (h : Y =ᵐ[μ] Z) :
    posExpectation μ Y = posExpectation μ Z :=
  lintegral_congr_ae <| h.mono fun _ hω ↦ congrArg ENNReal.ofReal hω

lemma negExpectation_congr_ae {Y Z : Ω → ℝ} (h : Y =ᵐ[μ] Z) :
    negExpectation μ Y = negExpectation μ Z :=
  posExpectation_congr_ae <| h.mono fun _ hω ↦ congrArg Neg.neg hω

lemma erealIntegral_congr_ae {Y Z : Ω → ℝ} (h : Y =ᵐ[μ] Z) :
    erealIntegral μ Y = erealIntegral μ Z := by
  rw [erealIntegral_def, erealIntegral_def, posExpectation_congr_ae h, negExpectation_congr_ae h]

lemma posExpectation_mono_ae {Y Z : Ω → ℝ} (h : Y ≤ᵐ[μ] Z) :
    posExpectation μ Y ≤ posExpectation μ Z :=
  lintegral_mono_ae <| h.mono fun _ hω ↦ ENNReal.ofReal_le_ofReal hω

lemma negExpectation_anti_ae {Y Z : Ω → ℝ} (h : Y ≤ᵐ[μ] Z) :
    negExpectation μ Z ≤ negExpectation μ Y :=
  posExpectation_mono_ae <| h.mono fun _ hω ↦ neg_le_neg hω

lemma posExpectation_eq_lintegral_posPart (μ : Measure Ω) (Y : Ω → ℝ) :
    posExpectation μ Y = ∫⁻ ω, ENNReal.ofReal (max (Y ω) 0) ∂μ :=
  lintegral_congr fun ω ↦ by rcases le_total (Y ω) 0 with h | h <;> simp [h]

lemma negExpectation_eq_lintegral_negPart (μ : Measure Ω) (Y : Ω → ℝ) :
    negExpectation μ Y = ∫⁻ ω, ENNReal.ofReal (max (-Y ω) 0) ∂μ :=
  lintegral_congr fun ω ↦ by rcases le_total (-Y ω) 0 with h | h <;> simp [h]

lemma posExpectation_lt_top_of_integrable_posPart {Y : Ω → ℝ}
    (h : Integrable (fun ω ↦ max (Y ω) 0) μ) : posExpectation μ Y < ⊤ := by
  rw [posExpectation_eq_lintegral_posPart]
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ le_max_right _ _)).mp
    h.hasFiniteIntegral

lemma negExpectation_lt_top_of_integrable_negPart {Y : Ω → ℝ}
    (h : Integrable (fun ω ↦ max (-Y ω) 0) μ) : negExpectation μ Y < ⊤ := by
  rw [negExpectation_eq_lintegral_negPart]
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ le_max_right _ _)).mp
    h.hasFiniteIntegral

private lemma enorm_eq_ofReal_add_ofReal_neg (y : ℝ) :
    ‖y‖ₑ = ENNReal.ofReal y + ENNReal.ofReal (-y) := by
  rw [Real.eNorm_eq_ofReal_abs]
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hy), add_zero]
  · rw [abs_of_nonpos hy, ENNReal.ofReal_of_nonpos hy, zero_add]

/-- For `AEMeasurable Y μ`, `posExpectation μ Y + negExpectation μ Y = ∫⁻ ω, ‖Y ω‖ₑ ∂μ`. -/
theorem posExpectation_add_negExpectation_eq_lintegral_enorm {Y : Ω → ℝ} (hY : AEMeasurable Y μ) :
    posExpectation μ Y + negExpectation μ Y = ∫⁻ ω, ‖Y ω‖ₑ ∂μ := by
  rw [posExpectation_def, negExpectation_def, ← lintegral_add_left' hY.ennreal_ofReal]
  exact lintegral_congr fun ω ↦ (enorm_eq_ofReal_add_ofReal_neg (Y ω)).symm

lemma posExpectation_lt_top_of_integrable {Y : Ω → ℝ} (hY : Integrable Y μ) :
    posExpectation μ Y < ⊤ :=
  (lintegral_mono fun ω ↦ by rw [enorm_eq_ofReal_add_ofReal_neg]; exact le_self_add).trans_lt
    hY.hasFiniteIntegral

lemma negExpectation_lt_top_of_integrable {Y : Ω → ℝ} (hY : Integrable Y μ) :
    negExpectation μ Y < ⊤ := posExpectation_lt_top_of_integrable hY.neg

/-- Characterization of Bochner integrability via finiteness of both `posExpectation` and
`negExpectation`. -/
theorem integrable_iff_pos_negExpectation_lt_top {Y : Ω → ℝ} (hY : AEMeasurable Y μ) :
    Integrable Y μ ↔ posExpectation μ Y < ⊤ ∧ negExpectation μ Y < ⊤ :=
  ⟨fun h ↦ ⟨posExpectation_lt_top_of_integrable h, negExpectation_lt_top_of_integrable h⟩,
    fun ⟨hp, hn⟩ ↦ ⟨hY.aestronglyMeasurable, by
      rw [HasFiniteIntegral, ← posExpectation_add_negExpectation_eq_lintegral_enorm hY]
      exact ENNReal.add_lt_top.mpr ⟨hp, hn⟩⟩⟩

private lemma erealIntegral_eq_coe_sub {Y : Ω → ℝ}
    (hp : posExpectation μ Y ≠ ⊤) (hn : negExpectation μ Y ≠ ⊤) :
    erealIntegral μ Y =
      (((posExpectation μ Y).toReal - (negExpectation μ Y).toReal : ℝ) : EReal) := by
  rw [erealIntegral, ← EReal.coe_ennreal_toReal hp, ← EReal.coe_ennreal_toReal hn, EReal.coe_sub]

/-- When `Y` is `μ`-integrable, `erealIntegral μ Y` equals the Bochner integral cast to `EReal`. -/
theorem erealIntegral_eq_integral_of_integrable {Y : Ω → ℝ} (hY : Integrable Y μ) :
    erealIntegral μ Y = ((∫ ω, Y ω ∂μ : ℝ) : EReal) := by
  rw [erealIntegral_eq_coe_sub (posExpectation_lt_top_of_integrable hY).ne
      (negExpectation_lt_top_of_integrable hY).ne,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hY, posExpectation, negExpectation]

/-- When `posExpectation μ Y = ⊤` and `negExpectation μ Y < ⊤`, `erealIntegral μ Y = ⊤`. -/
theorem erealIntegral_eq_top_of_pos_eq_top {Y : Ω → ℝ}
    (hpos : posExpectation μ Y = ⊤) (hneg : negExpectation μ Y < ⊤) : erealIntegral μ Y = ⊤ := by
  rw [erealIntegral_def, hpos, EReal.coe_ennreal_top]
  exact EReal.top_sub (EReal.coe_ennreal_eq_top_iff.not.mpr hneg.ne)

/-- When `posExpectation μ Y < ⊤` and `negExpectation μ Y = ⊤`, `erealIntegral μ Y = ⊥`. -/
theorem erealIntegral_eq_bot_of_neg_eq_top {Y : Ω → ℝ}
    (hpos : posExpectation μ Y < ⊤) (hneg : negExpectation μ Y = ⊤) : erealIntegral μ Y = ⊥ := by
  rw [erealIntegral_def, hneg, EReal.coe_ennreal_top, ← EReal.coe_ennreal_toReal hpos.ne]
  exact EReal.sub_top _

/-- Guarded negation of `erealIntegral`: whenever either `posExpectation μ Y < ⊤` or
`negExpectation μ Y < ⊤`, `erealIntegral μ (-Y) = -erealIntegral μ Y`. -/
theorem erealIntegral_neg {Y : Ω → ℝ}
    (h : posExpectation μ Y < ⊤ ∨ negExpectation μ Y < ⊤) :
    erealIntegral μ (-Y) = -erealIntegral μ Y := by
  rcases eq_or_ne (posExpectation μ Y) ⊤ with hp | hp
  · have hn : negExpectation μ Y < ⊤ := h.resolve_left (lt_irrefl ⊤ ∘ (hp ▸ ·))
    rw [erealIntegral_eq_top_of_pos_eq_top hp hn,
      erealIntegral_eq_bot_of_neg_eq_top (by simpa using hn) (by simpa using hp), EReal.neg_top]
  · rcases eq_or_ne (negExpectation μ Y) ⊤ with hn | hn
    · rw [erealIntegral_eq_bot_of_neg_eq_top hp.lt_top hn,
        erealIntegral_eq_top_of_pos_eq_top (by simpa using hn) (by simpa using hp.lt_top),
        EReal.neg_bot]
    · rw [erealIntegral_eq_coe_sub (by simpa using hn) (by simpa using hp),
        erealIntegral_eq_coe_sub hp hn, ← EReal.coe_neg, posExpectation_neg, negExpectation_neg,
        neg_sub]

/-- When `negExpectation μ Y < ⊤`, `erealIntegral μ Y ≠ ⊥` (`⊥ < erealIntegral μ Y`). -/
theorem erealIntegral_ne_bot_of_negExpectation_lt_top {Y : Ω → ℝ}
    (hneg : negExpectation μ Y < ⊤) : erealIntegral μ Y ≠ ⊥ := by
  rcases eq_or_ne (posExpectation μ Y) ⊤ with hpos | hpos
  · rw [erealIntegral_eq_top_of_pos_eq_top hpos hneg]; exact top_ne_bot
  · rw [erealIntegral_eq_coe_sub hpos hneg.ne]; exact EReal.coe_ne_bot _

lemma bot_lt_erealIntegral_of_negExpectation_lt_top {Y : Ω → ℝ}
    (hneg : negExpectation μ Y < ⊤) : ⊥ < erealIntegral μ Y :=
  bot_lt_iff_ne_bot.mpr (erealIntegral_ne_bot_of_negExpectation_lt_top hneg)

/-- When `posExpectation μ Y < ⊤`, `erealIntegral μ Y ≠ ⊤` (`erealIntegral μ Y < ⊤`). -/
theorem erealIntegral_ne_top_of_posExpectation_lt_top {Y : Ω → ℝ}
    (hpos : posExpectation μ Y < ⊤) : erealIntegral μ Y ≠ ⊤ := by
  intro htop
  have hneg := erealIntegral_ne_bot_of_negExpectation_lt_top (Y := -Y)
    ((negExpectation_neg Y).symm ▸ hpos)
  rw [erealIntegral_neg (Or.inl hpos), htop, EReal.neg_top] at hneg
  exact hneg rfl

lemma erealIntegral_lt_top_of_posExpectation_lt_top {Y : Ω → ℝ}
    (hpos : posExpectation μ Y < ⊤) : erealIntegral μ Y < ⊤ :=
  lt_top_iff_ne_top.mpr (erealIntegral_ne_top_of_posExpectation_lt_top hpos)

lemma erealIntegral_lt_top_iff_posExpectation_lt_top {Y : Ω → ℝ}
    (hneg : negExpectation μ Y < ⊤) : erealIntegral μ Y < ⊤ ↔ posExpectation μ Y < ⊤ := by
  rcases eq_or_ne (posExpectation μ Y) ⊤ with hpos | hpos
  · simp [erealIntegral_eq_top_of_pos_eq_top hpos hneg, hpos]
  · rw [erealIntegral_eq_coe_sub hpos hneg.ne]
    exact ⟨fun _ ↦ hpos.lt_top, fun _ ↦ EReal.coe_lt_top _⟩

/-- Under `AEMeasurable Y μ` and `negExpectation μ Y < ⊤`,
`erealIntegral μ Y < ⊤ ↔ Integrable Y μ`. -/
theorem erealIntegral_lt_top_iff_integrable {Y : Ω → ℝ} (hY : AEMeasurable Y μ)
    (hneg : negExpectation μ Y < ⊤) : erealIntegral μ Y < ⊤ ↔ Integrable Y μ := by
  rw [erealIntegral_lt_top_iff_posExpectation_lt_top hneg,
    integrable_iff_pos_negExpectation_lt_top hY]
  exact ⟨(⟨·, hneg⟩), (·.1)⟩

/-- Under `AEMeasurable Y μ` and `posExpectation μ Y < ⊤`,
`⊥ < erealIntegral μ Y ↔ Integrable Y μ`. -/
theorem bot_lt_erealIntegral_iff_integrable {Y : Ω → ℝ} (hY : AEMeasurable Y μ)
    (hpos : posExpectation μ Y < ⊤) : ⊥ < erealIntegral μ Y ↔ Integrable Y μ := by
  have h := erealIntegral_lt_top_iff_integrable hY.neg ((negExpectation_neg Y).symm ▸ hpos)
  rw [erealIntegral_neg (Or.inl hpos), ← EReal.neg_bot, EReal.neg_lt_neg_iff,
    integrable_neg_iff] at h
  exact h

/-- Monotonicity of `erealIntegral` under `Y ≤ᵐ[μ] Z` when `negExpectation μ Y < ⊤`. -/
theorem erealIntegral_mono_ae {Y Z : Ω → ℝ} (hneg : negExpectation μ Y < ⊤) (h : Y ≤ᵐ[μ] Z) :
    erealIntegral μ Y ≤ erealIntegral μ Z := by
  have hp_le := posExpectation_mono_ae h
  have hn_le := negExpectation_anti_ae h
  have hnegZ : negExpectation μ Z < ⊤ := hn_le.trans_lt hneg
  rcases eq_or_ne (posExpectation μ Z) ⊤ with hZ | hZ
  · rw [erealIntegral_eq_top_of_pos_eq_top hZ hnegZ]; exact le_top
  · have hY : posExpectation μ Y ≠ ⊤ := (hp_le.trans_lt hZ.lt_top).ne
    rw [erealIntegral_eq_coe_sub hY hneg.ne, erealIntegral_eq_coe_sub hZ hnegZ.ne,
      EReal.coe_le_coe_iff]
    linarith [ENNReal.toReal_mono hZ hp_le, ENNReal.toReal_mono hneg.ne hn_le]

/-- Monotonicity of `erealIntegral` under `Y ≤ᵐ[μ] Z` when `posExpectation μ Z < ⊤`. -/
theorem erealIntegral_mono_ae_of_posExpectation_lt_top {Y Z : Ω → ℝ}
    (hpos : posExpectation μ Z < ⊤) (h : Y ≤ᵐ[μ] Z) :
    erealIntegral μ Y ≤ erealIntegral μ Z := by
  have hposY : posExpectation μ Y < ⊤ := (posExpectation_mono_ae h).trans_lt hpos
  have h_anti := erealIntegral_mono_ae (Y := -Z) (Z := -Y) ((negExpectation_neg Z).symm ▸ hpos)
    (h.mono fun _ hω ↦ neg_le_neg hω)
  rwa [erealIntegral_neg (Or.inl hpos), erealIntegral_neg (Or.inl hposY),
    EReal.neg_le_neg_iff] at h_anti

lemma negExpectation_add_lt_top {Y Z : Ω → ℝ} (hY : AEMeasurable Y μ)
    (hnegY : negExpectation μ Y < ⊤) (hnegZ : negExpectation μ Z < ⊤) :
    negExpectation μ (Y + Z) < ⊤ :=
  ((lintegral_mono fun ω ↦ by
    rw [show -(Y + Z) ω = -Y ω + -Z ω by simp only [Pi.add_apply]; ring]
    exact ENNReal.ofReal_add_le).trans_eq (lintegral_add_left' hY.neg.ennreal_ofReal _)).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hnegY, hnegZ⟩)

lemma posExpectation_add_lt_top {Y Z : Ω → ℝ} (hY : AEMeasurable Y μ)
    (hposY : posExpectation μ Y < ⊤) (hposZ : posExpectation μ Z < ⊤) :
    posExpectation μ (Y + Z) < ⊤ := by
  have h := negExpectation_add_lt_top hY.neg ((negExpectation_neg Y).symm ▸ hposY)
    ((negExpectation_neg Z).symm ▸ hposZ)
  rwa [show (-Y) + (-Z) = -(Y + Z) by ext ω; simp [add_comm], negExpectation_neg] at h

private lemma posExpectation_add_eq_top_of_left {Y Z : Ω → ℝ} (hZ : AEMeasurable Z μ)
    (hposY : posExpectation μ Y = ⊤) (hnegZ : negExpectation μ Z < ⊤) :
    posExpectation μ (Y + Z) = ⊤ := by
  have hle : posExpectation μ Y ≤ posExpectation μ (Y + Z) + negExpectation μ Z :=
    (lintegral_mono fun ω ↦ by
      rw [show Y ω = (Y + Z) ω + (-Z ω) by simp [Pi.add_apply]]
      exact ENNReal.ofReal_add_le).trans_eq (lintegral_add_right' _ hZ.neg.ennreal_ofReal)
  by_contra h_ne; rw [hposY, top_le_iff] at hle
  exact (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr h_ne, hnegZ⟩).ne hle

/-- Additivity of `erealIntegral` for `AEMeasurable` summands with finite negative-part
integrals. -/
theorem erealIntegral_add {Y Z : Ω → ℝ} (hY : AEMeasurable Y μ) (hZ : AEMeasurable Z μ)
    (hnegY : negExpectation μ Y < ⊤) (hnegZ : negExpectation μ Z < ⊤) :
    erealIntegral μ (Y + Z) = erealIntegral μ Y + erealIntegral μ Z := by
  have hneg_add := negExpectation_add_lt_top hY hnegY hnegZ
  rcases eq_or_ne (posExpectation μ Y) ⊤ with hposY | hposY
  · rw [erealIntegral_eq_top_of_pos_eq_top (posExpectation_add_eq_top_of_left hZ hposY hnegZ)
      hneg_add, erealIntegral_eq_top_of_pos_eq_top hposY hnegY,
      EReal.top_add_of_ne_bot (erealIntegral_ne_bot_of_negExpectation_lt_top hnegZ)]
  · rcases eq_or_ne (posExpectation μ Z) ⊤ with hposZ | hposZ
    · have hc : Y + Z = Z + Y := add_comm Y Z
      rw [hc, erealIntegral_eq_top_of_pos_eq_top (posExpectation_add_eq_top_of_left hY hposZ hnegY)
        (hc ▸ hneg_add), erealIntegral_eq_top_of_pos_eq_top hposZ hnegZ,
        EReal.add_top_of_ne_bot (erealIntegral_ne_bot_of_negExpectation_lt_top hnegY)]
    · have hiY := (integrable_iff_pos_negExpectation_lt_top hY).mpr ⟨hposY.lt_top, hnegY⟩
      have hiZ := (integrable_iff_pos_negExpectation_lt_top hZ).mpr ⟨hposZ.lt_top, hnegZ⟩
      rw [erealIntegral_eq_integral_of_integrable (hiY.add hiZ),
        erealIntegral_eq_integral_of_integrable hiY, erealIntegral_eq_integral_of_integrable hiZ,
        ← EReal.coe_add, Pi.add_def, integral_add hiY hiZ]

/-- Additivity of `erealIntegral` for `AEMeasurable` summands with finite positive-part
integrals. -/
theorem erealIntegral_add_of_posExpectation_lt_top {Y Z : Ω → ℝ}
    (hY : AEMeasurable Y μ) (hZ : AEMeasurable Z μ)
    (hposY : posExpectation μ Y < ⊤) (hposZ : posExpectation μ Z < ⊤) :
    erealIntegral μ (Y + Z) = erealIntegral μ Y + erealIntegral μ Z := by
  have hpos_add := posExpectation_add_lt_top hY hposY hposZ
  have h := erealIntegral_add hY.neg hZ.neg ((negExpectation_neg Y).symm ▸ hposY)
    ((negExpectation_neg Z).symm ▸ hposZ)
  rw [show (-Y) + (-Z) = -(Y + Z) by ext ω; simp [add_comm],
    erealIntegral_neg (Or.inl hpos_add), erealIntegral_neg (Or.inl hposY),
    erealIntegral_neg (Or.inl hposZ),
    ← ereal_neg_add_of_ne_top (erealIntegral_ne_top_of_posExpectation_lt_top hposY)
      (erealIntegral_ne_top_of_posExpectation_lt_top hposZ),
    neg_inj] at h
  exact h

/-- Superadditivity of `erealIntegral` under `Y + Z ≤ᵐ[μ] W` when `Y` and `Z` have finite
negative-part integrals. -/
theorem erealIntegral_add_le {Y Z W : Ω → ℝ} (hY : AEMeasurable Y μ) (hZ : AEMeasurable Z μ)
    (hnegY : negExpectation μ Y < ⊤) (hnegZ : negExpectation μ Z < ⊤) (hle : Y + Z ≤ᵐ[μ] W) :
    erealIntegral μ Y + erealIntegral μ Z ≤ erealIntegral μ W :=
  (erealIntegral_add hY hZ hnegY hnegZ) ▸
    erealIntegral_mono_ae (negExpectation_add_lt_top hY hnegY hnegZ) hle

/-- Subadditivity of `erealIntegral` under `W ≤ᵐ[μ] Y + Z` when `Y` and `Z` have finite
positive-part integrals. -/
theorem erealIntegral_le_add {Y Z W : Ω → ℝ} (hY : AEMeasurable Y μ) (hZ : AEMeasurable Z μ)
    (hposY : posExpectation μ Y < ⊤) (hposZ : posExpectation μ Z < ⊤) (hle : W ≤ᵐ[μ] Y + Z) :
    erealIntegral μ W ≤ erealIntegral μ Y + erealIntegral μ Z :=
  (erealIntegral_add_of_posExpectation_lt_top hY hZ hposY hposZ) ▸
    erealIntegral_mono_ae_of_posExpectation_lt_top (posExpectation_add_lt_top hY hposY hposZ) hle

/-- Invariance of `posExpectation` under equality in distribution (`IdentDistrib`). -/
theorem posExpectation_eq_of_identDistrib {Y : Ω → ℝ} {Z : Ω' → ℝ} (h : IdentDistrib Y Z μ ν) :
    posExpectation μ Y = posExpectation ν Z :=
  (h.comp ENNReal.measurable_ofReal).lintegral_eq

/-- Invariance of `negExpectation` under equality in distribution (`IdentDistrib`). -/
theorem negExpectation_eq_of_identDistrib {Y : Ω → ℝ} {Z : Ω' → ℝ} (h : IdentDistrib Y Z μ ν) :
    negExpectation μ Y = negExpectation ν Z :=
  posExpectation_eq_of_identDistrib (h.comp measurable_neg)

/-- Invariance of `erealIntegral` under equality in distribution (`IdentDistrib`). -/
theorem erealIntegral_eq_of_identDistrib {Y : Ω → ℝ} {Z : Ω' → ℝ} (h : IdentDistrib Y Z μ ν) :
    erealIntegral μ Y = erealIntegral ν Z := by
  rw [erealIntegral_def, erealIntegral_def, posExpectation_eq_of_identDistrib h,
    negExpectation_eq_of_identDistrib h]

end ExtendedRealExpectation

section Witnesses

/-- Positive and negative witnesses for `IsSuperadditiveSeq` (with `superadditiveSeqLim = 1`). -/
theorem exists_isSuperadditiveSeq_and_not :
    (∃ u : ℕ → ℝ, IsSuperadditiveSeq u ∧ superadditiveSeqLim u = 1) ∧
      (∃ u : ℕ → ℝ, ¬ IsSuperadditiveSeq u) := by
  refine ⟨⟨fun n ↦ (n : ℝ), fun m n _ _ ↦ by push_cast; linarith, ?_⟩,
    ⟨fun _ ↦ 1, fun h ↦ by have h1 := h le_rfl le_rfl; norm_num at h1⟩⟩
  rw [superadditiveSeqLim_def]
  have himg : ((fun n : ℕ ↦ (n : ℝ) / (n : ℝ)) '' Set.Ici 1) = {1} := by
    ext x; simp only [Set.mem_image, Set.mem_Ici, Set.mem_singleton_iff]
    refine ⟨?_, fun hx ↦ ⟨1, le_rfl, by simp [hx]⟩⟩
    rintro ⟨n, hn, rfl⟩; exact div_self (Nat.cast_ne_zero.mpr (by omega))
  rw [himg, csSup_singleton]

/-- Positive and negative witnesses for `IsSubadditiveSeq`. -/
theorem exists_isSubadditiveSeq_and_not :
    (∃ u : ℕ → ℝ, IsSubadditiveSeq u ∧ subadditiveSeqLim u = -1) ∧
      (∃ u : ℕ → ℝ, ¬ IsSubadditiveSeq u) := by
  obtain ⟨⟨u, hu, hlim⟩, ⟨v, hv⟩⟩ := exists_isSuperadditiveSeq_and_not
  exact ⟨⟨-u, isSubadditiveSeq_neg_iff.mpr hu, by rw [subadditiveSeqLim_neg, hlim]⟩,
    ⟨-v, fun h ↦ hv (isSubadditiveSeq_neg_iff.mp h)⟩⟩

/-- Positive witness: `x m n = (n : ℝ) - (m : ℝ)` satisfies both `IsZeroSuperadditiveArray` and
`IsZeroSubadditiveArray` with `upperGrowthRate = 1`. -/
theorem isZeroSuperadditiveArray_sub :
    IsZeroSuperadditiveArray (fun m n : ℕ ↦ (n : ℝ) - (m : ℝ)) ∧
      IsZeroSubadditiveArray (fun m n : ℕ ↦ (n : ℝ) - (m : ℝ)) ∧
      upperGrowthRate (fun n : ℕ ↦ (n : ℝ) - (0 : ℝ)) = 1 :=
  ⟨⟨by simp, fun _ _ _ ↦ by linarith⟩, ⟨by simp, fun _ _ _ ↦ by linarith⟩,
    (tendsto_const_nhds.congr' <| by
      filter_upwards [Ioi_mem_atTop 0] with k hk
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      rw [sub_zero, ← ereal_coe_div_natCast, div_self hk0, EReal.coe_one]).limsup_eq⟩

/-- Negative witness: `x m n = if m = n then 0 else 1` satisfies `x 0 0 = 0`, fails
`IsZeroSuperadditiveArray`, and refutes `superadditive_sum_blocks_le` at `k = 1, q = 2`. -/
theorem not_isZeroSuperadditiveArray_indicator :
    let x : ℕ → ℕ → ℝ := fun m n ↦ if m = n then 0 else 1
    x 0 0 = 0 ∧ ¬ IsZeroSuperadditiveArray x ∧
      ¬ (∑ r ∈ range 2, x (r * 1) ((r + 1) * 1) ≤ x 0 (2 * 1)) := by
  refine ⟨by simp, fun h ↦ ?_, by norm_num [Finset.sum_range_succ]⟩
  have h12 := h.2 (show (1 : ℕ) ≤ 2 by decide); norm_num at h12

/-- Negative witness: `x m n = if m = n then 0 else -1` satisfies `x 0 0 = 0` and fails
`IsZeroSubadditiveArray`. -/
theorem not_isZeroSubadditiveArray_negIndicator :
    let x : ℕ → ℕ → ℝ := fun m n ↦ if m = n then 0 else -1
    x 0 0 = 0 ∧ ¬ IsZeroSubadditiveArray x := by
  refine ⟨by simp, fun h ↦ ?_⟩
  have h12 := h.2 (show (1 : ℕ) ≤ 2 by decide); norm_num at h12

/-- On `(ℕ, Measure.count)`, constant `1` has `erealIntegral = ⊤` while constant `-1` has
`erealIntegral = ⊥`. -/
theorem erealIntegral_count_one_and_neg_one :
    erealIntegral (Measure.count : Measure ℕ) (fun _ ↦ 1) = ⊤ ∧
      erealIntegral (Measure.count : Measure ℕ) (fun _ ↦ -1) = ⊥ := by
  have hp1 : posExpectation (Measure.count : Measure ℕ) (fun _ ↦ 1) = ⊤ := by simp [posExpectation]
  have hn1 : negExpectation (Measure.count : Measure ℕ) (fun _ ↦ 1) = 0 := by simp [negExpectation]
  have hp2 : posExpectation (Measure.count : Measure ℕ) (fun _ ↦ -1) = 0 := by simp [posExpectation]
  have hn2 : negExpectation (Measure.count : Measure ℕ) (fun _ ↦ -1) = ⊤ := by simp [negExpectation]
  exact ⟨erealIntegral_eq_top_of_pos_eq_top hp1 (by simp [hn1]),
    erealIntegral_eq_bot_of_neg_eq_top (by simp [hp2]) hn2⟩

end Witnesses

end PaperLib.ProbabilityTheory
