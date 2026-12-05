module

public import PaperLib.Probability.Independence.BlockFactor

/-!
# Stationary Time-Shift Rank Tests and Super-Uniformity Without Exchangeability

Finite-sample calibration of symmetric time-shift rank tests on stationary $\mathbb{Z}$-sequences:
- Window-$[-N, N]$ rank counts `shiftRankGeCount` and $p$-values `shiftRankPValueAt`,
  `shiftRankPValue`, with range bounds, `intCoordShift` equivariance, and measurability.
- Deterministic block-packing bounds `card_filter_shiftRankGeCount_le` and
  `card_filter_shiftRankPValueAt_le` on `Finset.range (N + 1)`.
- Factor-of-$2$ super-uniformity (`measureReal_shiftRankPValue_le_div`,
  `measureReal_shiftRankPValue_le_mul`, `measureReal_shiftRankPValue_le_two_mul`), specialized to
  `MeasurePreserving` maps (pointwise and a.e.) and `IsStationaryIntLaw`.
- $2$-periodic stationary law `intAlternatingLaw` on $\mathbb{Z} \to \mathrm{Bool}$ refuting
  $\mu(p_N \le u) \le u$ while attaining equality in $\lfloor (2N + 1) u \rfloor / (N + 1)$.

## Main declarations

- `ProbabilityTheory.shiftRankGeCount`, `ProbabilityTheory.shiftRankPValueAt`,
  `ProbabilityTheory.shiftRankPValue`.
- `ProbabilityTheory.card_filter_shiftRankGeCount_le`,
  `ProbabilityTheory.card_filter_shiftRankPValueAt_le`.
- `ProbabilityTheory.measureReal_shiftRankPValue_le_div`,
  `ProbabilityTheory.measureReal_shiftRankPValue_le_mul`,
  `ProbabilityTheory.measureReal_shiftRankPValue_le_two_mul`,
  `ProbabilityTheory.measureReal_shiftRankPValue_le_of_measurePreserving`,
  `ProbabilityTheory.measureReal_shiftRankPValue_le_of_measurePreserving_ae`,
  `ProbabilityTheory.measureReal_shiftRankPValue_le_of_isStationaryIntLaw`.
- `ProbabilityTheory.intAlternatingSeq`, `ProbabilityTheory.intOddAlternatingSeq`,
  `ProbabilityTheory.intAlternatingLaw`, `ProbabilityTheory.isStationaryIntLaw_intAlternatingLaw`,
  `ProbabilityTheory.measureReal_shiftRankPValue_intAlternatingLaw`,
  `ProbabilityTheory.exists_nontrivial_isStationaryIntLaw_shiftRankPValue_gt`.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory unitInterval
open scoped ENNReal

/-! ### Symmetric shift-rank counts and $p$-values on $\mathbb{Z}$-indexed score sequences -/

section ShiftRankDefs

/-- Symmetric window-$[-N, N]$ upper-tail rank count
$R_N(w; t) = |\{s \in \{-N, \dots, N\} : w(t) \le w(t + s)\}|$ of $w : \mathbb{Z} \to \mathbb{R}$
centered at time $t \in \mathbb{Z}$. -/
noncomputable def shiftRankGeCount (w : ℤ → ℝ) (N : ℕ) (t : ℤ) : ℕ := by
  classical exact ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun s ↦ w t ≤ w (t + s)).card

/-- Definitional expansion of `ProbabilityTheory.shiftRankGeCount`. -/
theorem shiftRankGeCount_def (w : ℤ → ℝ) (N : ℕ) :
    shiftRankGeCount w N = fun t ↦
      (by classical exact ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun s ↦ w t ≤ w (t + s)).card) :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.shiftRankGeCount`. -/
@[grind =] theorem shiftRankGeCount_apply (w : ℤ → ℝ) (N : ℕ) (t : ℤ) :
    shiftRankGeCount w N t =
      (by classical
          exact ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun s ↦ w t ≤ w (t + s)).card) := rfl

/-- Symmetric time-shift $p$-value $p_N(w; t) = R_N(w; t) / (2N + 1)$ at $t \in \mathbb{Z}$. -/
noncomputable def shiftRankPValueAt (w : ℤ → ℝ) (N : ℕ) (t : ℤ) : ℝ :=
  (shiftRankGeCount w N t : ℝ) / (2 * (N : ℝ) + 1)

/-- Definitional expansion of `ProbabilityTheory.shiftRankPValueAt`. -/
theorem shiftRankPValueAt_def (w : ℤ → ℝ) (N : ℕ) (t : ℤ) :
    shiftRankPValueAt w N t = (shiftRankGeCount w N t : ℝ) / (2 * (N : ℝ) + 1) := rfl

/-- Symmetric time-shift $p$-value $p_N(w) = p_N(w; 0) = R_N(w; 0) / (2N + 1)$ at $t = 0$. -/
noncomputable def shiftRankPValue (w : ℤ → ℝ) (N : ℕ) : ℝ := shiftRankPValueAt w N 0

/-- Definitional expansion of `ProbabilityTheory.shiftRankPValue`. -/
theorem shiftRankPValue_def (w : ℤ → ℝ) (N : ℕ) : shiftRankPValue w N = shiftRankPValueAt w N 0 :=
  rfl

private lemma two_mul_natCast_add_one_pos (N : ℕ) : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity

private lemma card_Icc_neg_natCast_natCast (N : ℕ) :
    (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by rw [Int.card_Icc]; omega

/-- Because $s = 0 \in [-N, N]$ satisfies $w(t) \le w(t + 0)$, $R_N(w; t) \ge 1$. -/
theorem one_le_shiftRankGeCount (w : ℤ → ℝ) (N : ℕ) (t : ℤ) : 1 ≤ shiftRankGeCount w N t := by
  classical rw [shiftRankGeCount_apply]
  exact Finset.one_le_card.2 ⟨0, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 (by omega), by simp⟩⟩

/-- The symmetric shift-rank count over $\{-N, \dots, N\}$ is at most $2N + 1$. -/
theorem shiftRankGeCount_le (w : ℤ → ℝ) (N : ℕ) (t : ℤ) : shiftRankGeCount w N t ≤ 2 * N + 1 := by
  classical rw [shiftRankGeCount_apply, ← card_Icc_neg_natCast_natCast N]
  exact Finset.card_filter_le _ _

/-- For a constant score sequence, `shiftRankGeCount` equals $2N + 1$. -/
@[simp] theorem shiftRankGeCount_const (c : ℝ) (N : ℕ) (t : ℤ) :
    shiftRankGeCount (fun _ ↦ c) N t = 2 * N + 1 := by
  classical rw [shiftRankGeCount_apply, Finset.filter_true_of_mem (fun _ _ ↦ le_rfl),
    card_Icc_neg_natCast_natCast]

/-- The time-$t$ shift-rank $p$-value is bounded below by $(2N + 1)^{-1}$. -/
theorem inv_le_shiftRankPValueAt (w : ℤ → ℝ) (N : ℕ) (t : ℤ) :
    (2 * (N : ℝ) + 1)⁻¹ ≤ shiftRankPValueAt w N t := by
  rw [shiftRankPValueAt_def, ← one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast one_le_shiftRankGeCount w N t)
    (two_mul_natCast_add_one_pos N).le

/-- The time-$t$ shift-rank $p$-value is strictly positive. -/
theorem shiftRankPValueAt_pos (w : ℤ → ℝ) (N : ℕ) (t : ℤ) : 0 < shiftRankPValueAt w N t :=
  (inv_pos.2 (two_mul_natCast_add_one_pos N)).trans_le (inv_le_shiftRankPValueAt w N t)

/-- The time-$t$ shift-rank $p$-value is bounded above by $1$. -/
theorem shiftRankPValueAt_le_one (w : ℤ → ℝ) (N : ℕ) (t : ℤ) : shiftRankPValueAt w N t ≤ 1 := by
  rw [shiftRankPValueAt_def, div_le_one (two_mul_natCast_add_one_pos N)]
  exact_mod_cast shiftRankGeCount_le w N t

/-- For a constant score sequence, `shiftRankPValueAt` equals $1$. -/
@[simp] theorem shiftRankPValueAt_const (c : ℝ) (N : ℕ) (t : ℤ) :
    shiftRankPValueAt (fun _ ↦ c) N t = 1 := by
  rw [shiftRankPValueAt_def, shiftRankGeCount_const]; push_cast
  exact div_self (two_mul_natCast_add_one_pos N).ne'

/-- The origin-centered shift-rank $p$-value is bounded below by $(2N + 1)^{-1}$. -/
theorem inv_le_shiftRankPValue (w : ℤ → ℝ) (N : ℕ) : (2 * (N : ℝ) + 1)⁻¹ ≤ shiftRankPValue w N :=
  inv_le_shiftRankPValueAt w N 0

/-- The origin-centered shift-rank $p$-value is strictly positive. -/
theorem shiftRankPValue_pos (w : ℤ → ℝ) (N : ℕ) : 0 < shiftRankPValue w N :=
  shiftRankPValueAt_pos w N 0

/-- The origin-centered shift-rank $p$-value is bounded above by $1$. -/
theorem shiftRankPValue_le_one (w : ℤ → ℝ) (N : ℕ) : shiftRankPValue w N ≤ 1 :=
  shiftRankPValueAt_le_one w N 0

/-- For a constant score sequence, `shiftRankPValue` equals $1$. -/
@[simp] theorem shiftRankPValue_const (c : ℝ) (N : ℕ) : shiftRankPValue (fun _ ↦ c) N = 1 :=
  shiftRankPValueAt_const c N 0

/-- Shift equivariance of `shiftRankGeCount` along `intCoordShift k`. -/
@[simp, grind =] theorem shiftRankGeCount_intShift (k : ℤ) (w : ℤ → ℝ) (N : ℕ) (t : ℤ) :
    shiftRankGeCount (intCoordShift k w) N t = shiftRankGeCount w N (t + k) := by
  classical
  simp only [shiftRankGeCount_apply, intCoordShift_apply]; congr 2 with s; rw [add_right_comm]

/-- Shift equivariance of `shiftRankPValueAt` along `intCoordShift k`. -/
@[simp, grind =] theorem shiftRankPValueAt_intShift (k : ℤ) (w : ℤ → ℝ) (N : ℕ) (t : ℤ) :
    shiftRankPValueAt (intCoordShift k w) N t = shiftRankPValueAt w N (t + k) := by
  rw [shiftRankPValueAt_def, shiftRankPValueAt_def, shiftRankGeCount_intShift]

/-- Evaluating `shiftRankPValue` on `intCoordShift k w` equals `shiftRankPValueAt w N k`. -/
@[simp, grind =] theorem shiftRankPValue_intShift (k : ℤ) (w : ℤ → ℝ) (N : ℕ) :
    shiftRankPValue (intCoordShift k w) N = shiftRankPValueAt w N k := by
  rw [shiftRankPValue_def, shiftRankPValueAt_intShift, zero_add]

/-- Measurability of `ω ↦ shiftRankGeCount (W · ω) N t` when every `W s` is measurable. -/
theorem measurable_shiftRankGeCount {Ω : Type*} [MeasurableSpace Ω] {W : ℤ → Ω → ℝ}
    (hW : ∀ s, Measurable (W s)) (N : ℕ) (t : ℤ) :
    Measurable fun ω ↦ shiftRankGeCount (fun s ↦ W s ω) N t := by
  classical
  rw [show (fun ω ↦ shiftRankGeCount (fun s ↦ W s ω) N t) =
      fun ω ↦ ∑ s ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), if W t ω ≤ W (t + s) ω then 1 else 0 by
    ext ω; simp [shiftRankGeCount_apply, Finset.sum_boole]]
  exact Finset.measurable_sum _ fun s _ ↦
    Measurable.ite (measurableSet_le (hW t) (hW (t + s))) measurable_const measurable_const

/-- Measurability of `ω ↦ shiftRankPValueAt (W · ω) N t` when every `W s` is measurable. -/
theorem measurable_shiftRankPValueAt {Ω : Type*} [MeasurableSpace Ω] {W : ℤ → Ω → ℝ}
    (hW : ∀ s, Measurable (W s)) (N : ℕ) (t : ℤ) :
    Measurable fun ω ↦ shiftRankPValueAt (fun s ↦ W s ω) N t :=
  ((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp
    (measurable_shiftRankGeCount hW N t)).div_const _

/-- Measurability of `ω ↦ shiftRankPValue (W · ω) N` when every `W s` is measurable. -/
theorem measurable_shiftRankPValue {Ω : Type*} [MeasurableSpace Ω] {W : ℤ → Ω → ℝ}
    (hW : ∀ s, Measurable (W s)) (N : ℕ) :
    Measurable fun ω ↦ shiftRankPValue (fun s ↦ W s ω) N :=
  measurable_shiftRankPValueAt hW N 0

end ShiftRankDefs

/-! ### Deterministic block-packing bound on `Finset.range (N + 1)` -/

section BlockPacking

/-- Deterministic block-packing bound: for every score sequence $w : \mathbb{Z} \to \mathbb{R}$,
window half-width $N \in \mathbb{N}$, and threshold $k \in \mathbb{N}$, at most $k$ indices in
$\{0, \dots, N\}$ satisfy $R_N(w; j) \le k$. -/
theorem card_filter_shiftRankGeCount_le (w : ℤ → ℝ) (N k : ℕ) :
    (by classical
        exact ((Finset.range (N + 1)).filter fun j : ℕ ↦ shiftRankGeCount w N (j : ℤ) ≤ k).card) ≤
      k := by
  classical
  let S := (Finset.range (N + 1)).filter fun j : ℕ ↦ shiftRankGeCount w N (j : ℤ) ≤ k
  change S.card ≤ k
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  · obtain ⟨j₀, hj₀S, hj₀_min⟩ := S.exists_min_image (fun j : ℕ ↦ w (j : ℤ)) hS
    have hj₀_lt : j₀ < N + 1 := Finset.mem_range.1 (Finset.mem_filter.1 hj₀S).1
    have hj₀_le : shiftRankGeCount w N (j₀ : ℤ) ≤ k := (Finset.mem_filter.1 hj₀S).2
    let T := (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun s ↦ w (j₀ : ℤ) ≤ w ((j₀ : ℤ) + s)
    have hcard : S.card ≤ T.card := by
      refine Finset.card_le_card_of_injOn (fun i : ℕ ↦ (i : ℤ) - (j₀ : ℤ)) (fun i hi ↦ ?_) ?_
      · have hi_lt : i < N + 1 := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
        refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 (by dsimp only; omega), ?_⟩
        dsimp only; rw [add_sub_cancel]; exact hj₀_min i hi
      · intro i₁ _ i₂ _ heq; dsimp only at heq; omega
    exact hcard.trans (by simpa only [shiftRankGeCount_apply] using hj₀_le)

/-- Deterministic $p$-value block-packing bound: for every $w : \mathbb{Z} \to \mathbb{R}$,
$N \in \mathbb{N}$, and $u \ge 0$, at most $\lfloor (2N + 1) u \rfloor$ indices in $\{0, \dots, N\}$
satisfy $p_N(w; j) \le u$. -/
theorem card_filter_shiftRankPValueAt_le (w : ℤ → ℝ) (N : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (by classical
        exact ((Finset.range (N + 1)).filter fun j : ℕ ↦ shiftRankPValueAt w N (j : ℤ) ≤ u).card) ≤
      ⌊(2 * (N : ℝ) + 1) * u⌋₊ := by
  classical
  have hpos : (0 : ℝ) < 2 * (N : ℝ) + 1 := two_mul_natCast_add_one_pos N
  have hiff : ∀ j : ℕ, shiftRankPValueAt w N (j : ℤ) ≤ u ↔
      shiftRankGeCount w N (j : ℤ) ≤ ⌊(2 * (N : ℝ) + 1) * u⌋₊ := fun j ↦ by
    rw [shiftRankPValueAt_def, div_le_iff₀ hpos, mul_comm u,
      Nat.le_floor_iff (mul_nonneg hpos.le hu)]
  simp_rw [hiff]; exact card_filter_shiftRankGeCount_le w N ⌊(2 * (N : ℝ) + 1) * u⌋₊

end BlockPacking

/-! ### Finite-sample factor-of-$2$ super-uniformity under stationarity -/

section SuperUniformity

/-- Discrete-grid super-uniformity
$\mathbb{P}(p_N(W) \le u) \le \lfloor (2N + 1) u \rfloor / (N + 1)$ under rank-event probability
invariance across $\{0, \dots, N\}$. -/
theorem measureReal_shiftRankPValue_le_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℤ → Ω → ℝ} (hW : ∀ s, Measurable (W s)) (N : ℕ) {u : ℝ}
    (hu : 0 ≤ u) (hshift : ∀ j ∈ Finset.range (N + 1),
      P.real {ω | shiftRankPValueAt (fun s ↦ W s ω) N (j : ℤ) ≤ u} =
        P.real {ω | shiftRankPValue (fun s ↦ W s ω) N ≤ u}) :
    P.real {ω | shiftRankPValue (fun s ↦ W s ω) N ≤ u} ≤
      (⌊(2 * (N : ℝ) + 1) * u⌋₊ : ℝ) / ((N : ℝ) + 1) := by
  classical
  let E : ℕ → Set Ω := fun j ↦ {ω | shiftRankPValueAt (fun s ↦ W s ω) N (j : ℤ) ≤ u}
  have hE : ∀ j, MeasurableSet (E j) := fun j ↦
    measurableSet_le (measurable_shiftRankPValueAt hW N (j : ℤ)) measurable_const
  have hint : ∀ j, Integrable ((E j).indicator (1 : Ω → ℝ)) P := fun j ↦
    (integrable_const (1 : ℝ)).indicator (hE j)
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hsum : ((N : ℝ) + 1) * P.real {ω | shiftRankPValue (fun s ↦ W s ω) N ≤ u} =
      ∫ ω, (∑ j ∈ Finset.range (N + 1), (E j).indicator (1 : Ω → ℝ) ω) ∂P := by
    calc ((N : ℝ) + 1) * P.real {ω | shiftRankPValue (fun s ↦ W s ω) N ≤ u}
      _ = ∑ j ∈ Finset.range (N + 1), P.real (E j) := by
          rw [Finset.sum_congr rfl hshift, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast; rfl
      _ = ∑ j ∈ Finset.range (N + 1), ∫ ω, (E j).indicator (1 : Ω → ℝ) ω ∂P :=
          Finset.sum_congr rfl fun j _ ↦ (integral_indicator_one (hE j)).symm
      _ = ∫ ω, (∑ j ∈ Finset.range (N + 1), (E j).indicator (1 : Ω → ℝ) ω) ∂P :=
          (integral_finsetSum (Finset.range (N + 1)) fun j _ ↦ hint j).symm
  have hpt : ∀ ω : Ω, ∑ j ∈ Finset.range (N + 1), (E j).indicator (1 : Ω → ℝ) ω ≤
      (⌊(2 * (N : ℝ) + 1) * u⌋₊ : ℝ) := fun ω ↦ by
    rw [show ∑ j ∈ Finset.range (N + 1), (E j).indicator (1 : Ω → ℝ) ω =
      (((Finset.range (N + 1)).filter
        fun j : ℕ ↦ shiftRankPValueAt (fun s ↦ W s ω) N (j : ℤ) ≤ u).card : ℝ) by
      simp [E, Set.indicator_apply, Finset.sum_boole]]
    exact_mod_cast card_filter_shiftRankPValueAt_le (fun s ↦ W s ω) N hu
  have hle : ∫ ω, (∑ j ∈ Finset.range (N + 1), (E j).indicator (1 : Ω → ℝ) ω) ∂P ≤
      (⌊(2 * (N : ℝ) + 1) * u⌋₊ : ℝ) := by
    simpa using integral_mono (integrable_finsetSum (Finset.range (N + 1)) fun j _ ↦ hint j)
      (integrable_const _) hpt
  rw [le_div_iff₀ hNpos, mul_comm]; exact hsum.le.trans hle

/-- Rational-factor super-uniformity bound $\mathbb{P}(p_N(W) \le u) \le \frac{2N + 1}{N + 1} u$
under rank-event probability invariance across $\{0, \dots, N\}$. -/
theorem measureReal_shiftRankPValue_le_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℤ → Ω → ℝ} (hW : ∀ s, Measurable (W s)) (N : ℕ) {u : ℝ}
    (hu : 0 ≤ u) (hshift : ∀ j ∈ Finset.range (N + 1),
      P.real {ω | shiftRankPValueAt (fun s ↦ W s ω) N (j : ℤ) ≤ u} =
        P.real {ω | shiftRankPValue (fun s ↦ W s ω) N ≤ u}) :
    P.real {ω | shiftRankPValue (fun s ↦ W s ω) N ≤ u} ≤
      (2 * (N : ℝ) + 1) / ((N : ℝ) + 1) * u := by
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hfloor : (⌊(2 * (N : ℝ) + 1) * u⌋₊ : ℝ) ≤ (2 * (N : ℝ) + 1) * u :=
    Nat.floor_le (mul_nonneg (two_mul_natCast_add_one_pos N).le hu)
  exact (measureReal_shiftRankPValue_le_div hW N hu hshift).trans
    (by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hfloor hNpos.le)

/-- Factor-of-$2$ super-uniformity bound $\mathbb{P}(p_N(W) \le u) \le 2 u$ under rank-event
probability invariance across $\{0, \dots, N\}$. -/
theorem measureReal_shiftRankPValue_le_two_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℤ → Ω → ℝ} (hW : ∀ s, Measurable (W s)) (N : ℕ) {u : ℝ}
    (hu : 0 ≤ u) (hshift : ∀ j ∈ Finset.range (N + 1),
      P.real {ω | shiftRankPValueAt (fun s ↦ W s ω) N (j : ℤ) ≤ u} =
        P.real {ω | shiftRankPValue (fun s ↦ W s ω) N ≤ u}) :
    P.real {ω | shiftRankPValue (fun s ↦ W s ω) N ≤ u} ≤ 2 * u := by
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hrat : (2 * (N : ℝ) + 1) / ((N : ℝ) + 1) ≤ 2 := (div_le_iff₀ hNpos).2 (by linarith)
  exact (measureReal_shiftRankPValue_le_mul hW N hu hshift).trans
    (mul_le_mul_of_nonneg_right hrat hu)

private lemma ae_shiftRankPValue_comp_iterate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → Ω} (hS : MeasurePreserving S P P) {W : ℤ → Ω → ℝ}
    (hcomm : ∀ s : ℤ, (fun ω ↦ W s (S ω)) =ᵐ[P] W (s + 1)) (N : ℕ) (j : ℕ) :
    (fun ω ↦ shiftRankPValue (fun s ↦ W s (S^[j] ω)) N) =ᵐ[P]
      fun ω ↦ shiftRankPValueAt (fun s ↦ W s ω) N (j : ℤ) := by
  have hiter : ∀ (k : ℕ) (s : ℤ), (fun ω ↦ W s (S^[k] ω)) =ᵐ[P] W (s + (k : ℤ)) := by
    intro k; induction k with
    | zero => intro s; simp
    | succ k ih =>
      intro s
      have h1 : (fun ω ↦ W s (S^[k] (S ω))) =ᵐ[P] fun ω ↦ W (s + (k : ℤ)) (S ω) :=
        hS.quasiMeasurePreserving.ae_eq_comp (ih s)
      have h2 : (fun ω ↦ W s (S^[k + 1] ω)) =ᵐ[P] fun ω ↦ W (s + (k : ℤ)) (S ω) := by
        simpa only [Function.iterate_succ_apply] using h1
      exact h2.trans (by simpa [add_assoc] using hcomm (s + (k : ℤ)))
  filter_upwards [(Finset.eventually_all _).2
    fun s (_ : s ∈ insert (0 : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ))) ↦ hiter j s] with ω hω
  classical
  have h0 : W 0 (S^[j] ω) = W (j : ℤ) ω := by simpa using hω 0 (Finset.mem_insert_self 0 _)
  have hcard : shiftRankGeCount (fun s ↦ W s (S^[j] ω)) N 0 =
      shiftRankGeCount (fun s ↦ W s ω) N (j : ℤ) := by
    simp only [shiftRankGeCount_apply, zero_add]; congr 1
    refine Finset.filter_congr fun s hs ↦ ?_
    rw [h0, show W s (S^[j] ω) = W ((j : ℤ) + s) ω by
      simpa [add_comm] using hω s (Finset.mem_insert_of_mem hs)]
  rw [shiftRankPValue_def, shiftRankPValueAt_def, shiftRankPValueAt_def, hcard]

private lemma measureReal_shiftRankPValueAt_eq_of_measurePreserving_ae {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {S : Ω → Ω} (hS : MeasurePreserving S P P)
    {W : ℤ → Ω → ℝ} (hW : ∀ s, Measurable (W s))
    (hcomm : ∀ s : ℤ, (fun ω ↦ W s (S ω)) =ᵐ[P] W (s + 1)) (N : ℕ) (u : ℝ) (j : ℕ) :
    P.real {ω | shiftRankPValueAt (fun s ↦ W s ω) N (j : ℤ) ≤ u} =
      P.real {ω | shiftRankPValue (fun s ↦ W s ω) N ≤ u} := by
  let E0 : Set Ω := {ω | shiftRankPValue (fun s ↦ W s ω) N ≤ u}
  have hE0 : MeasurableSet E0 := measurableSet_le (measurable_shiftRankPValue hW N) measurable_const
  have hae_set : (S^[j] ⁻¹' E0 : Set Ω) =ᵐ[P]
      {ω | shiftRankPValueAt (fun s ↦ W s ω) N (j : ℤ) ≤ u} := by
    filter_upwards [ae_shiftRankPValue_comp_iterate hS hcomm N j] with ω hω
    simp [E0, hω]
  rw [Measure.real, ← measure_congr hae_set, (hS.iterate j).measure_preimage hE0.nullMeasurableSet,
    ← Measure.real]

/-- Discrete-grid, rational-factor, and factor-of-$2$ super-uniformity bounds for $W$
almost-everywhere shift-semiconjugate to a measure-preserving map $S : \Omega \to \Omega$. -/
theorem measureReal_shiftRankPValue_le_of_measurePreserving_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → Ω} (hS : MeasurePreserving S P P)
    {W : ℤ → Ω → ℝ} (hW : ∀ s, Measurable (W s))
    (hcomm : ∀ s : ℤ, (fun ω ↦ W s (S ω)) =ᵐ[P] W (s + 1)) (N : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | shiftRankPValue (fun s ↦ W s ω) N ≤ u} ≤
        (⌊(2 * (N : ℝ) + 1) * u⌋₊ : ℝ) / ((N : ℝ) + 1) ∧
      P.real {ω | shiftRankPValue (fun s ↦ W s ω) N ≤ u} ≤
        (2 * (N : ℝ) + 1) / ((N : ℝ) + 1) * u ∧
      P.real {ω | shiftRankPValue (fun s ↦ W s ω) N ≤ u} ≤ 2 * u :=
  have hshift := fun j (_ : j ∈ Finset.range (N + 1)) ↦
    measureReal_shiftRankPValueAt_eq_of_measurePreserving_ae hS hW hcomm N u j
  ⟨measureReal_shiftRankPValue_le_div hW N hu hshift,
    measureReal_shiftRankPValue_le_mul hW N hu hshift,
    measureReal_shiftRankPValue_le_two_mul hW N hu hshift⟩

/-- Discrete-grid, rational-factor, and factor-of-$2$ super-uniformity bounds for $W$ pointwise
shift-semiconjugate ($W_s(S\omega) = W_{s+1}(\omega)$) to a measure-preserving map $S$. -/
theorem measureReal_shiftRankPValue_le_of_measurePreserving {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → Ω} (hS : MeasurePreserving S P P)
    {W : ℤ → Ω → ℝ} (hW : ∀ s, Measurable (W s)) (hcomm : ∀ s ω, W s (S ω) = W (s + 1) ω)
    (N : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | shiftRankPValue (fun s ↦ W s ω) N ≤ u} ≤
        (⌊(2 * (N : ℝ) + 1) * u⌋₊ : ℝ) / ((N : ℝ) + 1) ∧
      P.real {ω | shiftRankPValue (fun s ↦ W s ω) N ≤ u} ≤
        (2 * (N : ℝ) + 1) / ((N : ℝ) + 1) * u ∧
      P.real {ω | shiftRankPValue (fun s ↦ W s ω) N ≤ u} ≤ 2 * u :=
  measureReal_shiftRankPValue_le_of_measurePreserving_ae hS hW
    (fun s ↦ Filter.Eventually.of_forall (hcomm s)) N hu

/-- Discrete-grid, rational-factor, and factor-of-$2$ super-uniformity bounds for any measurable
shift-equivariant functional $W_s(\omega) = f(\theta_s \omega)$ under `IsStationaryIntLaw μ`. -/
theorem measureReal_shiftRankPValue_le_of_isStationaryIntLaw {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℤ → α)} (hμ : IsStationaryIntLaw μ) {f : (ℤ → α) → ℝ} (hf : Measurable f)
    (N : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    μ.real {ω | shiftRankPValue (fun s ↦ f (intCoordShift s ω)) N ≤ u} ≤
        (⌊(2 * (N : ℝ) + 1) * u⌋₊ : ℝ) / ((N : ℝ) + 1) ∧
      μ.real {ω | shiftRankPValue (fun s ↦ f (intCoordShift s ω)) N ≤ u} ≤
        (2 * (N : ℝ) + 1) / ((N : ℝ) + 1) * u ∧
      μ.real {ω | shiftRankPValue (fun s ↦ f (intCoordShift s ω)) N ≤ u} ≤ 2 * u := by
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  exact measureReal_shiftRankPValue_le_of_measurePreserving
    (W := fun s ω ↦ f (intCoordShift s ω)) ⟨measurable_intCoordShift 1, hμ.map_intShift 1⟩
    (fun s ↦ hf.comp (measurable_intCoordShift s))
    (fun s ω ↦ congrArg f (by rw [intShift_intShift, add_comm])) N hu

end SuperUniformity

/-! ### Two-periodic stationary sharpness and failure of uninflated super-uniformity -/

section SharpnessWitness

/-- Deterministic $2$-periodic Boolean sequence $\omega_{\mathrm{even}}(n) = \mathrm{Even}(n)$
taking `true` on even integers and `false` on odd integers. -/
def intAlternatingSeq : ℤ → Bool := fun n ↦ decide (Even n)

/-- Definitional expansion of `ProbabilityTheory.intAlternatingSeq`. -/
theorem intAlternatingSeq_def : intAlternatingSeq = fun n ↦ decide (Even n) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.intAlternatingSeq`. -/
@[simp, grind =] theorem intAlternatingSeq_apply (n : ℤ) : intAlternatingSeq n = decide (Even n) :=
  rfl

/-- Deterministic $2$-periodic Boolean sequence $\omega_{\mathrm{odd}}(n) = \neg \mathrm{Even}(n)$
taking `false` on even integers and `true` on odd integers. -/
def intOddAlternatingSeq : ℤ → Bool := fun n ↦ !decide (Even n)

/-- Definitional expansion of `ProbabilityTheory.intOddAlternatingSeq`. -/
theorem intOddAlternatingSeq_def : intOddAlternatingSeq = fun n ↦ !decide (Even n) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.intOddAlternatingSeq`. -/
@[simp, grind =] theorem intOddAlternatingSeq_apply (n : ℤ) :
    intOddAlternatingSeq n = !decide (Even n) := rfl

/-- Equal-weight $2$-periodic stationary mixture
$\frac{1}{2} \delta_{\omega_{\mathrm{even}}} + \frac{1}{2} \delta_{\omega_{\mathrm{odd}}}$ on
$\mathbb{Z} \to \mathrm{Bool}$. -/
noncomputable def intAlternatingLaw : Measure (ℤ → Bool) :=
  bernoulliMeasure intAlternatingSeq intOddAlternatingSeq ⟨1 / 2, by norm_num, by norm_num⟩

/-- Definitional expansion of `ProbabilityTheory.intAlternatingLaw`. -/
theorem intAlternatingLaw_def : intAlternatingLaw =
    bernoulliMeasure intAlternatingSeq intOddAlternatingSeq ⟨1 / 2, by norm_num, by norm_num⟩ := rfl

private lemma intShift_intAlternatingSeq (k : ℤ) :
    intCoordShift k intAlternatingSeq =
      if Even k then intAlternatingSeq else intOddAlternatingSeq := by
  ext n; by_cases hk : Even k <;> by_cases hn : Even n <;> simp [hk, hn, Int.even_add]

private lemma intShift_intOddAlternatingSeq (k : ℤ) :
    intCoordShift k intOddAlternatingSeq =
      if Even k then intOddAlternatingSeq else intAlternatingSeq := by
  ext n; by_cases hk : Even k <;> by_cases hn : Even n <;> simp [hk, hn, Int.even_add]

/-- The equal-weight $2$-periodic alternating mixture `intAlternatingLaw` on $\mathbb{Z} \to
\mathrm{Bool}$ is a stationary integer law. -/
theorem isStationaryIntLaw_intAlternatingLaw : IsStationaryIntLaw intAlternatingLaw := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hlaw : intAlternatingLaw = bernoulliMeasure intAlternatingSeq intOddAlternatingSeq half :=
    rfl
  have hhalf : symm half = half := Subtype.ext (by simp [half]; norm_num)
  have hsymm : bernoulliMeasure intOddAlternatingSeq intAlternatingSeq half =
      bernoulliMeasure intAlternatingSeq intOddAlternatingSeq half := by
    rw [bernoulliMeasure_def, bernoulliMeasure_def, hhalf, add_comm]
  rw [hlaw]; refine ⟨inferInstance, fun k ↦ ?_⟩
  rw [map_bernoulliMeasure' _ _ (measurable_intCoordShift k), intShift_intAlternatingSeq,
    intShift_intOddAlternatingSeq]
  by_cases hk : Even k
  · simp [hk]
  · simp only [hk, ↓reduceIte]; exact hsymm

private lemma shiftRankPValue_intAlternatingSeq_one :
    shiftRankPValue (fun s ↦ if intAlternatingSeq s then (1 : ℝ) else 0) 1 = 1 / 3 := by
  classical
  rw [shiftRankPValue_def, shiftRankPValueAt_def, show
    shiftRankGeCount (fun s ↦ if intAlternatingSeq s then (1 : ℝ) else 0) 1 0 = 1 by
      rw [shiftRankGeCount_apply]
      change ((Finset.Icc (-1 : ℤ) 1).filter fun s ↦ (if intAlternatingSeq 0 then (1 : ℝ) else 0) ≤
        if intAlternatingSeq (0 + s) then (1 : ℝ) else 0).card = 1
      rw [show Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} by decide]
      norm_num [Finset.filter_insert, Finset.filter_singleton]]
  norm_num

private lemma shiftRankPValue_intOddAlternatingSeq_one :
    shiftRankPValue (fun s ↦ if intOddAlternatingSeq s then (1 : ℝ) else 0) 1 = 1 := by
  classical
  rw [shiftRankPValue_def, shiftRankPValueAt_def, show
    shiftRankGeCount (fun s ↦ if intOddAlternatingSeq s then (1 : ℝ) else 0) 1 0 = 3 by
      rw [shiftRankGeCount_apply]
      change ((Finset.Icc (-1 : ℤ) 1).filter fun s ↦
        (if intOddAlternatingSeq 0 then (1 : ℝ) else 0) ≤
          if intOddAlternatingSeq (0 + s) then (1 : ℝ) else 0).card = 3
      rw [show Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} by decide]
      norm_num [Finset.filter_insert, Finset.filter_singleton]]
  norm_num

/-- Sharpness of the discrete shift-rank bound and failure of uninflated super-uniformity: under
`intAlternatingLaw` on $\mathbb{Z} \to \mathrm{Bool}$ with $N = 1$,
$W_s(\omega) = \mathbf{1}_{\{\omega(s) = \mathrm{true}\}}$, and $u = 1 / 3$, the rejection
probability equals $1 / 2 = \lfloor (2 \cdot 1 + 1) \cdot (1 / 3) \rfloor / (1 + 1) > 1 / 3$. -/
theorem measureReal_shiftRankPValue_intAlternatingLaw :
    intAlternatingLaw.real
        {ω | shiftRankPValue (fun s ↦ if ω s then (1 : ℝ) else 0) 1 ≤ 1 / 3} = 1 / 2 ∧
      (⌊(2 * (1 : ℝ) + 1) * (1 / 3 : ℝ)⌋₊ : ℝ) / ((1 : ℝ) + 1) = 1 / 2 := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hlaw : intAlternatingLaw = bernoulliMeasure intAlternatingSeq intOddAlternatingSeq half :=
    rfl
  let E : Set (ℤ → Bool) := {ω | shiftRankPValue (fun s ↦ if ω s then (1 : ℝ) else 0) 1 ≤ 1 / 3}
  have hW : ∀ s : ℤ, Measurable fun ω : ℤ → Bool ↦ if ω s then (1 : ℝ) else 0 := fun s ↦
    Measurable.ite ((measurableSet_singleton true).preimage (measurable_pi_apply s))
      measurable_const measurable_const
  have hE : MeasurableSet E := measurableSet_le (measurable_shiftRankPValue hW 1) measurable_const
  have hmem : intAlternatingSeq ∈ E := by
    change shiftRankPValue (fun s ↦ if intAlternatingSeq s then (1 : ℝ) else 0) 1 ≤ 1 / 3
    rw [shiftRankPValue_intAlternatingSeq_one]
  have hnotMem : intOddAlternatingSeq ∉ E := by
    change ¬ shiftRankPValue (fun s ↦ if intOddAlternatingSeq s then (1 : ℝ) else 0) 1 ≤ 1 / 3
    rw [shiftRankPValue_intOddAlternatingSeq_one]; norm_num
  refine ⟨?_, ?_⟩
  · change intAlternatingLaw.real E = 1 / 2
    rw [hlaw, bernoulliMeasure_real_apply_of_mem_of_notMem half hE hmem hnotMem]
  · rw [show (2 * (1 : ℝ) + 1) * (1 / 3 : ℝ) = 1 by norm_num, Nat.floor_one]; norm_num

/-- `[Nontrivial]` witness that a stationary law on $\mathbb{Z} \to \alpha$ can strictly violate
uninflated Type-I calibration $\mu(p_N \le u) \le u$ while achieving equality in the refined
stationary bound $\lfloor (2N + 1) u \rfloor / (N + 1)$. -/
theorem exists_nontrivial_isStationaryIntLaw_shiftRankPValue_gt :
    ∃ (α : Type) (_ : Nontrivial α) (_ : MeasurableSpace α) (μ : Measure (ℤ → α))
      (f : (ℤ → α) → ℝ) (N : ℕ) (u : ℝ),
      IsStationaryIntLaw μ ∧ Measurable f ∧ 0 ≤ u ∧ u ≤ 1 ∧
        u < μ.real {ω | shiftRankPValue (fun s ↦ f (intCoordShift s ω)) N ≤ u} ∧
        μ.real {ω | shiftRankPValue (fun s ↦ f (intCoordShift s ω)) N ≤ u} =
          (⌊(2 * (N : ℝ) + 1) * u⌋₊ : ℝ) / ((N : ℝ) + 1) := by
  refine ⟨Bool, inferInstance, inferInstance, intAlternatingLaw,
    fun ω ↦ if ω 0 then (1 : ℝ) else 0, 1, 1 / 3, isStationaryIntLaw_intAlternatingLaw,
    Measurable.ite ((measurableSet_singleton true).preimage (measurable_pi_apply 0))
      measurable_const measurable_const, by norm_num, by norm_num, ?_, ?_⟩
  · have h := measureReal_shiftRankPValue_intAlternatingLaw.1
    simp only [intCoordShift_apply, zero_add]; linarith
  · have h := measureReal_shiftRankPValue_intAlternatingLaw
    simp only [intCoordShift_apply, zero_add]; exact h.1.trans (by simpa using h.2.symm)

end SharpnessWitness

end ProbabilityTheory
