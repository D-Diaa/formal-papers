module

public import PaperLib.Analysis.Complex.ThreeCircles
public import PaperLib.Analysis.MeromorphicDifference.GrowthOrder
public import PaperLib.Analysis.Nevanlinna.Counting
public import PaperLib.Analysis.SpecialFunctions.IteratedLog
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# Iterated Positive Logarithms and $(p, q)$-Growth Order Definitions

This module defines the iterated positive logarithm `Real.iteratedPosLog` and the generalized
$(p, q)$-growth invariants of meromorphic and entire functions on `ℂ`: the $(p, q)$-order,
$(p, q)$-lower order, index pairs, $(p, q)$-type, $(p, q)$-lower type, $(p, q)$-exponent of
convergence of poles, and their maximum-modulus counterparts for entire functions, generalizing
classical Nevanlinna order (`p = 1, q = 1`) and hyper-order (`p = 2, q = 1`).

## Main declarations

* `Real.iteratedPosLog`, `Real.iteratedPosLog_def`, `Real.iteratedPosLog_zero`,
  `Real.iteratedPosLog_succ`, `Real.iteratedPosLog_one`, `Real.iteratedPosLog_add`,
  `Real.iteratedPosLog_nonneg`, `Real.monotoneOn_iteratedPosLog`,
  `Real.iteratedPosLog_le_iteratedPosLog`, `Real.iteratedPosLog_eq_iteratedLog`,
  `Real.iteratedPosLog_le_iff_le_iteratedExp`, `Real.lt_iteratedPosLog_iff_iteratedExp_lt`,
  `Real.iteratedPosLog_lt_iff_lt_iteratedExp`, `Real.iteratedPosLog_const_mul_le`,
  `Real.iteratedPosLog_add_le`, `Real.iteratedExp_mul_iteratedLog_eq`,
  `Real.tendsto_iteratedLog_add_const_div`, `Real.tendsto_iteratedLog_const_mul_div`,
  `Real.tendsto_iteratedLog_rpow_div`: iterated positive logarithms, threshold equivalences
  with `Real.iteratedExp`, additive/multiplicative stability, and asymptotic `iteratedLog`
  quotient stability.
* `ValueDistribution.pqOrder`, `ValueDistribution.pqLowerOrder`, `ValueDistribution.HasIndexPair`,
  `ValueDistribution.pqType`, `ValueDistribution.pqLowerType`, `ValueDistribution.pqPoleExponent`,
  `ValueDistribution.entirePQOrder`, `ValueDistribution.entirePQLowerOrder`,
  `ValueDistribution.entirePQType`, `ValueDistribution.entirePQLowerType`: $(p, q)$-growth
  invariants and index pairs with untagged `*_def` and `*_iff` characterizations.
* `ValueDistribution.pqOrder_two_one_eq_hyperOrder`, `ValueDistribution.pqPoleExponent_le_pqOrder`,
  `ValueDistribution.pqOrder_const`, `ValueDistribution.pqLowerOrder_const`,
  `ValueDistribution.hasIndexPair_exp_one_one`, `ValueDistribution.not_hasIndexPair_exp_two_one`,
  `ValueDistribution.not_hasIndexPair_exp_zero_zero`: elementary bridges, constant-function
  witnesses, and `Complex.exp` index-pair sanity checks.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Real

/-! ### Iterated Positive Logarithms and Asymptotic Stability -/

/-- The `j`-fold iterated positive part of the logarithm: `iteratedPosLog 0 = id` and
`iteratedPosLog (j + 1) = Real.posLog ∘ iteratedPosLog j`. -/
noncomputable def iteratedPosLog : ℕ → ℝ → ℝ
  | 0 => id
  | j + 1 => posLog ∘ iteratedPosLog j

/-- Pointwise iteration formula `Real.iteratedPosLog j x = Real.posLog^[j] x`. -/
theorem iteratedPosLog_def (j : ℕ) (x : ℝ) : iteratedPosLog j x = posLog^[j] x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change posLog (iteratedPosLog j x) = _
    rw [Function.iterate_succ_apply', ih]

/-- Base case `Real.iteratedPosLog 0 x = x`. -/
@[simp, grind =]
theorem iteratedPosLog_zero (x : ℝ) : iteratedPosLog 0 x = x := by
  rw [iteratedPosLog_def, Function.iterate_zero, id_eq]

/-- Recursive step `Real.iteratedPosLog (j + 1) x = log⁺ (Real.iteratedPosLog j x)`. -/
@[simp, grind =]
theorem iteratedPosLog_succ (j : ℕ) (x : ℝ) :
    iteratedPosLog (j + 1) x = posLog (iteratedPosLog j x) := by
  rw [iteratedPosLog_def, Function.iterate_succ_apply', iteratedPosLog_def]

/-- Order-one iterated positive logarithm agrees with `Real.posLog`. -/
theorem iteratedPosLog_one (x : ℝ) : iteratedPosLog 1 x = posLog x := by
  rw [iteratedPosLog_succ, iteratedPosLog_zero]

/-- Additive composition law:
`Real.iteratedPosLog (i + j) x = Real.iteratedPosLog i (Real.iteratedPosLog j x)`. -/
theorem iteratedPosLog_add (i j : ℕ) (x : ℝ) :
    iteratedPosLog (i + j) x = iteratedPosLog i (iteratedPosLog j x) := by
  induction i with
  | zero => simp
  | succ i ih => simp [Nat.succ_add, ih]

/-- For every `j ≥ 1` and `x : ℝ`, `0 ≤ Real.iteratedPosLog j x`. -/
theorem iteratedPosLog_nonneg {j : ℕ} (hj : 1 ≤ j) (x : ℝ) : 0 ≤ iteratedPosLog j x := by
  cases j with
  | zero => omega
  | succ m =>
    rw [iteratedPosLog_succ]
    exact posLog_nonneg

/-- Monotonicity of `Real.iteratedPosLog j` on `[0, ∞)`. -/
theorem monotoneOn_iteratedPosLog (j : ℕ) :
    MonotoneOn (iteratedPosLog j) (Set.Ici 0) := by
  induction j with
  | zero =>
    intro x _ y _ hxy
    simpa [iteratedPosLog_zero] using hxy
  | succ j ih =>
    intro x hx y hy hxy
    rw [iteratedPosLog_succ, iteratedPosLog_succ]
    have hx' : -1 ≤ iteratedPosLog j x := by
      cases j with
      | zero => rw [iteratedPosLog_zero]; linarith [Set.mem_Ici.mp hx]
      | succ m => linarith [iteratedPosLog_nonneg (j := m + 1) (by omega) x]
    exact posLog_le_posLog hx' (ih hx hy hxy)

/-- Pointwise monotonicity of `Real.iteratedPosLog j` for `0 ≤ x ≤ y`. -/
theorem iteratedPosLog_le_iteratedPosLog {j : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    iteratedPosLog j x ≤ iteratedPosLog j y :=
  monotoneOn_iteratedPosLog j hx (hx.trans hxy) hxy

/-- Agreement of `Real.iteratedPosLog j` with `Real.iteratedLog j` above `iteratedExp (j - 1) 1`. -/
theorem iteratedPosLog_eq_iteratedLog (j : ℕ) {x : ℝ}
    (hx : j = 0 ∨ iteratedExp (j - 1) 1 ≤ x) :
    iteratedPosLog j x = iteratedLog j x := by
  induction j with
  | zero => rw [iteratedPosLog_zero, iteratedLog_zero]
  | succ m ih =>
    have hm : iteratedExp m 1 ≤ x := by
      rcases hx with h0 | hle
      · omega
      · simpa using hle
    have hprev : m = 0 ∨ iteratedExp (m - 1) 1 ≤ x := by
      rcases m with _ | k
      · exact Or.inl rfl
      · exact Or.inr ((iteratedExp_lt_iteratedExp_succ k 1).le.trans hm)
    rw [iteratedPosLog_succ, iteratedLog_succ, ih hprev]
    have hlog1 : 1 ≤ iteratedLog m x := by
      cases m with
      | zero => simpa using hm
      | succ k => exact one_le_iteratedLog (le_refl (k + 1)) hm
    exact posLog_eq_log (by rw [abs_of_nonneg (zero_le_one.trans hlog1)]; exact hlog1)

/-- Threshold equivalence: for `0 ≤ x` and `0 ≤ y`,
`Real.iteratedPosLog p x ≤ y ↔ x ≤ Real.iteratedExp p y`. -/
theorem iteratedPosLog_le_iff_le_iteratedExp (p : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    iteratedPosLog p x ≤ y ↔ x ≤ iteratedExp p y := by
  induction p generalizing y with
  | zero => simp
  | succ p ih =>
    rw [iteratedPosLog_succ, iteratedExp_succ_apply]
    have hpos : posLog (iteratedPosLog p x) ≤ y ↔ iteratedPosLog p x ≤ exp y := by
      rw [posLog_eq_log_max_one (by
        cases p with
        | zero => simpa using hx
        | succ m => exact iteratedPosLog_nonneg (by omega) x)]
      rw [log_le_iff_le_exp (zero_lt_one.trans_le (le_max_left 1 _))]
      exact ⟨fun h ↦ (le_max_right 1 _).trans h, fun h ↦ max_le (one_le_exp hy) h⟩
    exact hpos.trans (ih (exp_pos y).le)

/-- Strict threshold equivalence: for `0 ≤ x` and `0 ≤ y`,
`y < Real.iteratedPosLog p x ↔ Real.iteratedExp p y < x`. -/
theorem lt_iteratedPosLog_iff_iteratedExp_lt (p : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y < iteratedPosLog p x ↔ iteratedExp p y < x := by
  rw [← not_le, iteratedPosLog_le_iff_le_iteratedExp p hx hy, not_le]

/-- Upper strict threshold equivalence (valid for `p = 0 ∨ 0 < y`). -/
theorem iteratedPosLog_lt_iff_lt_iteratedExp {p : ℕ} {x y : ℝ} (hx : 0 ≤ x)
    (hy : p = 0 ∨ 0 < y) :
    iteratedPosLog p x < y ↔ x < iteratedExp p y := by
  induction p generalizing y with
  | zero => simp
  | succ p ih =>
    have hy0 : 0 < y := hy.resolve_left (Nat.succ_ne_zero p)
    rw [iteratedPosLog_succ, iteratedExp_succ_apply]
    have hpos : posLog (iteratedPosLog p x) < y ↔ iteratedPosLog p x < exp y := by
      rw [posLog_eq_log_max_one (by
        cases p with
        | zero => simpa using hx
        | succ m => exact iteratedPosLog_nonneg (by omega) x)]
      rw [log_lt_iff_lt_exp (zero_lt_one.trans_le (le_max_left 1 _))]
      exact ⟨fun h ↦ lt_of_le_of_lt (le_max_right 1 _) h,
        fun h ↦ max_lt (Real.one_lt_exp_iff.mpr hy0) h⟩
    exact hpos.trans (ih (Or.inr (exp_pos y)))

/-- Multiplicative additive-shift bound for `Real.iteratedPosLog`: for `j ≥ 1` and `C ≥ 1`, there
exists `K ≥ 0` such that `iteratedPosLog j (C * x) ≤ K + iteratedPosLog j x` for all `x ≥ 0`. -/
theorem iteratedPosLog_const_mul_le {j : ℕ} (hj : 1 ≤ j) {C : ℝ} (hC : 1 ≤ C) :
    ∃ K ≥ 0, ∀ x ≥ 0, iteratedPosLog j (C * x) ≤ K + iteratedPosLog j x := by
  cases j with
  | zero => omega
  | succ j =>
    induction j with
    | zero =>
      refine ⟨log C, log_nonneg hC, fun x _ ↦ ?_⟩
      have hpos : posLog C = log C :=
        posLog_eq_log (by rw [abs_of_nonneg (zero_le_one.trans hC)]; exact hC)
      simpa [iteratedPosLog_one, hpos, add_comm] using posLog_mul (x := C) (y := x)
    | succ j ih =>
      obtain ⟨K₀, hK₀_nn, hK₀⟩ := ih (by omega)
      refine ⟨log 2 + posLog K₀, add_nonneg (log_nonneg (by norm_num)) posLog_nonneg,
        fun x hx ↦ ?_⟩
      have hstep : iteratedPosLog (j + 1) (C * x) ≤ K₀ + iteratedPosLog (j + 1) x := hK₀ x hx
      have h1 : posLog (iteratedPosLog (j + 1) (C * x)) ≤
          posLog (K₀ + iteratedPosLog (j + 1) x) :=
        posLog_le_posLog (by linarith [iteratedPosLog_nonneg (j := j + 1) (by omega) (C * x)]) hstep
      have h2 : posLog (K₀ + iteratedPosLog (j + 1) x) ≤
          log 2 + posLog K₀ + posLog (iteratedPosLog (j + 1) x) := posLog_add
      simpa [iteratedPosLog_succ, add_assoc] using h1.trans h2

/-- Additive max bound for `Real.iteratedPosLog`: for `j ≥ 1`, there exists `K ≥ 0` such that
`iteratedPosLog j (x + y) ≤ K + max (iteratedPosLog j x) (iteratedPosLog j y)` for `x, y ≥ 0`. -/
theorem iteratedPosLog_add_le {j : ℕ} (hj : 1 ≤ j) :
    ∃ K ≥ 0, ∀ x ≥ 0, ∀ y ≥ 0,
      iteratedPosLog j (x + y) ≤ K + max (iteratedPosLog j x) (iteratedPosLog j y) := by
  obtain ⟨K, hK_nn, hK⟩ := iteratedPosLog_const_mul_le hj (C := 2) (by norm_num)
  refine ⟨K, hK_nn, fun x hx y hy ↦ ?_⟩
  have hxy : x + y ≤ 2 * max x y := by linarith [le_max_left x y, le_max_right x y]
  have h1 : iteratedPosLog j (x + y) ≤ iteratedPosLog j (2 * max x y) :=
    iteratedPosLog_le_iteratedPosLog (add_nonneg hx hy) hxy
  have h2 : iteratedPosLog j (2 * max x y) ≤ K + iteratedPosLog j (max x y) :=
    hK (max x y) (le_max_of_le_left hx)
  have hmax : iteratedPosLog j (max x y) = max (iteratedPosLog j x) (iteratedPosLog j y) := by
    rcases le_total x y with hle | hle
    · rw [max_eq_right hle, max_eq_right (iteratedPosLog_le_iteratedPosLog hx hle)]
    · rw [max_eq_left hle, max_eq_left (iteratedPosLog_le_iteratedPosLog hy hle)]
  exact h1.trans (h2.trans_eq (by rw [hmax]))

/-- Power-representation identity: for `p ≥ 1`, `q ≥ 1`, and `r > iteratedExp (q - 1) 0`,
`iteratedExp p (σ * iteratedLog q r) = iteratedExp (p - 1) ((iteratedLog (q - 1) r) ^ σ)`. -/
theorem iteratedExp_mul_iteratedLog_eq {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (σ : ℝ) {r : ℝ}
    (hr : iteratedExp (q - 1) 0 < r) :
    iteratedExp p (σ * iteratedLog q r) =
      iteratedExp (p - 1) ((iteratedLog (q - 1) r) ^ σ) := by
  have hpeq : p = (p - 1) + 1 := by omega
  have hqeq : q = (q - 1) + 1 := by omega
  have hpos : 0 < iteratedLog (q - 1) r := iteratedLog_pos_of_iteratedExp_lt (le_refl _) hr
  conv_lhs =>
    rw [hpeq, iteratedExp_succ_apply, hqeq, iteratedLog_succ, mul_comm,
      ← Real.rpow_def_of_pos hpos]

/-- Adding a constant `c` inside `iteratedLog q` (`q ≥ 1`) preserves asymptotic equivalence. -/
theorem tendsto_iteratedLog_add_const_div (q : ℕ) (hq : 1 ≤ q) (c : ℝ) :
    Tendsto (fun r ↦ iteratedLog q (r + c) / iteratedLog q r) atTop (𝓝 1) := by
  cases q with
  | zero => omega
  | succ q =>
    induction q with
    | zero =>
      have h1 : Tendsto (fun r : ℝ ↦ log (1 + c / r) / log r) atTop (𝓝 0) := by
        have harg : Tendsto (fun r : ℝ ↦ (1 : ℝ) + c / r) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
        rw [add_zero] at harg
        have hnum : Tendsto (fun r : ℝ ↦ log (1 + c / r)) atTop (𝓝 0) := by
          have ht := (continuousAt_log one_ne_zero).tendsto.comp harg
          simpa [Function.comp_def, log_one] using ht
        exact hnum.div_atTop tendsto_log_atTop
      have hlim : Tendsto (fun r : ℝ ↦ 1 + log (1 + c / r) / log r) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add h1
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (max 1 (-c))] with r hr
      have hr1 : 1 < r := (le_max_left 1 (-c)).trans_lt hr
      have hr0 : 0 < r := zero_lt_one.trans hr1
      have hrc : 0 < r + c := by linarith [(le_max_right 1 (-c)).trans_lt hr]
      have hlogr : log r ≠ 0 := (log_pos hr1).ne'
      have h1c : 1 + c / r = (r + c) / r := by field_simp [hr0.ne']
      simp only [iteratedLog_succ, iteratedLog_zero]
      rw [h1c, log_div hrc.ne' hr0.ne']
      field_simp [hlogr]
      ring
    | succ q ih =>
      have hlog_ratio : Tendsto (fun r ↦ log (iteratedLog (q + 1) (r + c) /
          iteratedLog (q + 1) r)) atTop (𝓝 0) := by
        have ht := (continuousAt_log one_ne_zero).tendsto.comp (ih (by omega))
        simpa [Function.comp_def, log_one] using ht
      have hnum : Tendsto (fun r ↦ log (iteratedLog (q + 1) (r + c) / iteratedLog (q + 1) r) /
          log (iteratedLog (q + 1) r)) atTop (𝓝 0) :=
        hlog_ratio.div_atTop (tendsto_log_atTop.comp (tendsto_iteratedLog_atTop (q + 1)))
      have hlim : Tendsto (fun r ↦ 1 + log (iteratedLog (q + 1) (r + c) / iteratedLog (q + 1) r) /
          log (iteratedLog (q + 1) r)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add hnum
      refine hlim.congr' ?_
      filter_upwards [(tendsto_iteratedLog_atTop (q + 1)).eventually_gt_atTop 1,
        ((tendsto_iteratedLog_atTop (q + 1)).comp
          (tendsto_id.atTop_add tendsto_const_nhds)).eventually_gt_atTop 0] with r hr1 hr2
      have hlogr : log (iteratedLog (q + 1) r) ≠ 0 := (log_pos hr1).ne'
      have hr2' : 0 < iteratedLog (q + 1) (r + c) := hr2
      change 1 + log (iteratedLog (q + 1) (r + c) / iteratedLog (q + 1) r) /
          log (iteratedLog (q + 1) r) =
        log (iteratedLog (q + 1) (r + c)) / log (iteratedLog (q + 1) r)
      rw [log_div hr2'.ne' (zero_lt_one.trans hr1).ne']
      field_simp [hlogr]
      ring

/-- Scaling by a positive constant `a > 0` inside `iteratedLog q` (`q ≥ 1`) preserves asymptotic
equivalence. -/
theorem tendsto_iteratedLog_const_mul_div (q : ℕ) (hq : 1 ≤ q) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun r ↦ iteratedLog q (a * r) / iteratedLog q r) atTop (𝓝 1) := by
  cases q with
  | zero => omega
  | succ q =>
    induction q with
    | zero =>
      have hlim : Tendsto (fun r : ℝ ↦ 1 + log a / log r) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_log_atTop)
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr1
      have hr0 : 0 < r := zero_lt_one.trans hr1
      have hlogr : log r ≠ 0 := (log_pos hr1).ne'
      simp only [iteratedLog_succ, iteratedLog_zero]
      rw [log_mul ha.ne' hr0.ne']
      field_simp [hlogr]
      ring
    | succ q ih =>
      have hlog_ratio : Tendsto (fun r ↦ log (iteratedLog (q + 1) (a * r) /
          iteratedLog (q + 1) r)) atTop (𝓝 0) := by
        have ht := (continuousAt_log one_ne_zero).tendsto.comp (ih (by omega))
        simpa [Function.comp_def, log_one] using ht
      have hnum : Tendsto (fun r ↦ log (iteratedLog (q + 1) (a * r) / iteratedLog (q + 1) r) /
          log (iteratedLog (q + 1) r)) atTop (𝓝 0) :=
        hlog_ratio.div_atTop (tendsto_log_atTop.comp (tendsto_iteratedLog_atTop (q + 1)))
      have hlim : Tendsto (fun r ↦ 1 + log (iteratedLog (q + 1) (a * r) / iteratedLog (q + 1) r) /
          log (iteratedLog (q + 1) r)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add hnum
      refine hlim.congr' ?_
      filter_upwards [(tendsto_iteratedLog_atTop (q + 1)).eventually_gt_atTop 1,
        ((tendsto_iteratedLog_atTop (q + 1)).comp
          (tendsto_id.const_mul_atTop ha)).eventually_gt_atTop 0] with r hr1 hr2
      have hlogr : log (iteratedLog (q + 1) r) ≠ 0 := (log_pos hr1).ne'
      have hr2' : 0 < iteratedLog (q + 1) (a * r) := hr2
      change 1 + log (iteratedLog (q + 1) (a * r) / iteratedLog (q + 1) r) /
          log (iteratedLog (q + 1) r) =
        log (iteratedLog (q + 1) (a * r)) / log (iteratedLog (q + 1) r)
      rw [log_div hr2'.ne' (zero_lt_one.trans hr1).ne']
      field_simp [hlogr]
      ring

/-- Power dilation `r ↦ r ^ α` (`α > 0`) inside `iteratedLog q` (`q ≥ 2`) preserves asymptotic
equivalence. -/
theorem tendsto_iteratedLog_rpow_div (q : ℕ) (hq : 2 ≤ q) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun r ↦ iteratedLog q (r ^ α) / iteratedLog q r) atTop (𝓝 1) := by
  have hev : ∀ᶠ r : ℝ in atTop,
      iteratedLog (q - 1) (α * log r) / iteratedLog (q - 1) (log r) =
        iteratedLog q (r ^ α) / iteratedLog q r := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hqeq : q = (q - 1) + 1 := by omega
    conv_rhs => rw [hqeq, iteratedLog_add (q - 1) 1, iteratedLog_add (q - 1) 1,
      iteratedLog_one, iteratedLog_one, log_rpow hr]
  have ht := (tendsto_iteratedLog_const_mul_div (q - 1) (by omega) hα).comp tendsto_log_atTop
  exact ht.congr' hev

end Real

namespace ValueDistribution

open Real

/-! ### $(p, q)$-Growth Invariants and Index Pairs -/

section Definitions

/-- The `(p, q)`-order of a complex map `f : ℂ → ℂ`, defined as
`limsup_{r → ∞} iteratedPosLog p (characteristic f ⊤ r) / iteratedLog q r` in `ℝ≥0∞`. -/
noncomputable def pqOrder (p q : ℕ) (f : ℂ → ℂ) : ℝ≥0∞ :=
  limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (characteristic f ⊤ r) / iteratedLog q r))
    atTop

/-- Definitional formula for `ValueDistribution.pqOrder`. -/
theorem pqOrder_def (p q : ℕ) (f : ℂ → ℂ) :
    pqOrder p q f =
      limsup (fun r : ℝ ↦
        ENNReal.ofReal (iteratedPosLog p (characteristic f ⊤ r) / iteratedLog q r)) atTop := by
  rw [pqOrder]

/-- The `(p, q)`-lower order of a complex map `f : ℂ → ℂ`, defined as
`liminf_{r → ∞} iteratedPosLog p (characteristic f ⊤ r) / iteratedLog q r` in `ℝ≥0∞`. -/
noncomputable def pqLowerOrder (p q : ℕ) (f : ℂ → ℂ) : ℝ≥0∞ :=
  liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (characteristic f ⊤ r) / iteratedLog q r))
    atTop

/-- Definitional formula for `ValueDistribution.pqLowerOrder`. -/
theorem pqLowerOrder_def (p q : ℕ) (f : ℂ → ℂ) :
    pqLowerOrder p q f =
      liminf (fun r : ℝ ↦
        ENNReal.ofReal (iteratedPosLog p (characteristic f ⊤ r) / iteratedLog q r)) atTop := by
  rw [pqLowerOrder]

/-- `(p, q)` is an index pair for `f : ℂ → ℂ` if `f` is transcendental meromorphic, `1 ≤ q ≤ p`,
the `(p, q)`-order `pqOrder p q f` is finite and strictly exceeds `1` (when `p = q ≥ 2`) or `0`
(otherwise), and, when `q ≥ 2`, `pqOrder (p - 1) (q - 1) f` is not positive and finite (i.e.,
either `0` or `⊤`). -/
def HasIndexPair (p q : ℕ) (f : ℂ → ℂ) : Prop :=
  IsTranscendental f ∧ 1 ≤ q ∧ q ≤ p ∧
    (if p = q ∧ 2 ≤ p then (1 : ℝ≥0∞) else 0) < pqOrder p q f ∧ pqOrder p q f < ⊤ ∧
    (2 ≤ q → ¬ (0 < pqOrder (p - 1) (q - 1) f ∧ pqOrder (p - 1) (q - 1) f < ⊤))

/-- Definitional characterization of `ValueDistribution.HasIndexPair`. -/
theorem hasIndexPair_def (p q : ℕ) (f : ℂ → ℂ) :
    HasIndexPair p q f ↔
      IsTranscendental f ∧ 1 ≤ q ∧ q ≤ p ∧
        (if p = q ∧ 2 ≤ p then (1 : ℝ≥0∞) else 0) < pqOrder p q f ∧ pqOrder p q f < ⊤ ∧
        (2 ≤ q → ¬ (0 < pqOrder (p - 1) (q - 1) f ∧ pqOrder (p - 1) (q - 1) f < ⊤)) := by
  rw [HasIndexPair]

/-- Characterization of `ValueDistribution.HasIndexPair` expressing the `q ≥ 2` non-degeneracy
condition as `pqOrder (p - 1) (q - 1) f = 0 ∨ pqOrder (p - 1) (q - 1) f = ⊤`. -/
theorem hasIndexPair_iff (p q : ℕ) (f : ℂ → ℂ) :
    HasIndexPair p q f ↔
      IsTranscendental f ∧ 1 ≤ q ∧ q ≤ p ∧
        (if p = q ∧ 2 ≤ p then (1 : ℝ≥0∞) else 0) < pqOrder p q f ∧ pqOrder p q f < ⊤ ∧
        (2 ≤ q → pqOrder (p - 1) (q - 1) f = 0 ∨ pqOrder (p - 1) (q - 1) f = ⊤) := by
  rw [hasIndexPair_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun _ ↦ ?_
  rw [not_and]
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases eq_or_ne (pqOrder (p - 1) (q - 1) f) 0 with h0 | hne0
    · exact Or.inl h0
    · exact Or.inr (top_le_iff.mp (not_lt.mp (h (pos_iff_ne_zero.mpr hne0))))
  · rintro (h0 | htop) hpos
    · exact (h0 ▸ hpos).false.elim
    · simp [htop]

/-- The `(p, q)`-type of `f : ℂ → ℂ` relative to its `(p, q)`-order `ρ = (pqOrder p q f).toReal`.
Intended for `1 ≤ p`, `1 ≤ q`, and positive finite `(p, q)`-order `0 < pqOrder p q f < ⊤`
(since `(⊤ : ℝ≥0∞).toReal = 0` and `0 - 1 = 0` in `ℕ` produce degenerate values outside that
regime). -/
noncomputable def pqType (p q : ℕ) (f : ℂ → ℂ) : ℝ≥0∞ :=
  limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog (p - 1) (characteristic f ⊤ r) /
    (iteratedLog (q - 1) r) ^ (pqOrder p q f).toReal)) atTop

/-- Definitional formula for `ValueDistribution.pqType`. -/
theorem pqType_def (p q : ℕ) (f : ℂ → ℂ) :
    pqType p q f =
      limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog (p - 1) (characteristic f ⊤ r) /
        (iteratedLog (q - 1) r) ^ (pqOrder p q f).toReal)) atTop := by
  rw [pqType]

/-- The `(p, q)`-lower type of `f : ℂ → ℂ` relative to `λ = (pqLowerOrder p q f).toReal`.
Intended for `1 ≤ p`, `1 ≤ q`, and positive finite `(p, q)`-lower order
`0 < pqLowerOrder p q f < ⊤` (since `(⊤ : ℝ≥0∞).toReal = 0` and `0 - 1 = 0` in `ℕ` produce
degenerate values outside that regime). -/
noncomputable def pqLowerType (p q : ℕ) (f : ℂ → ℂ) : ℝ≥0∞ :=
  liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog (p - 1) (characteristic f ⊤ r) /
    (iteratedLog (q - 1) r) ^ (pqLowerOrder p q f).toReal)) atTop

/-- Definitional formula for `ValueDistribution.pqLowerType`. -/
theorem pqLowerType_def (p q : ℕ) (f : ℂ → ℂ) :
    pqLowerType p q f =
      liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog (p - 1) (characteristic f ⊤ r) /
        (iteratedLog (q - 1) r) ^ (pqLowerOrder p q f).toReal)) atTop := by
  rw [pqLowerType]

/-- The `(p, q)`-exponent of convergence of poles of `f : ℂ → ℂ`, defined via
`logCounting f ⊤ r`. -/
noncomputable def pqPoleExponent (p q : ℕ) (f : ℂ → ℂ) : ℝ≥0∞ :=
  limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (logCounting f ⊤ r) / iteratedLog q r))
    atTop

/-- Definitional formula for `ValueDistribution.pqPoleExponent`. -/
theorem pqPoleExponent_def (p q : ℕ) (f : ℂ → ℂ) :
    pqPoleExponent p q f =
      limsup (fun r : ℝ ↦
        ENNReal.ofReal (iteratedPosLog p (logCounting f ⊤ r) / iteratedLog q r)) atTop := by
  rw [pqPoleExponent]

/-- The maximum-modulus `(p, q)`-order of `f : ℂ → ℂ`, defined via `Complex.circleMaxNorm f 0 r`.
-/
noncomputable def entirePQOrder (p q : ℕ) (f : ℂ → ℂ) : ℝ≥0∞ :=
  limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog (p + 1) (Complex.circleMaxNorm f 0 r) /
    iteratedLog q r)) atTop

/-- Definitional formula for `ValueDistribution.entirePQOrder`. -/
theorem entirePQOrder_def (p q : ℕ) (f : ℂ → ℂ) :
    entirePQOrder p q f =
      limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog (p + 1) (Complex.circleMaxNorm f 0 r) /
        iteratedLog q r)) atTop := by
  rw [entirePQOrder]

/-- The maximum-modulus `(p, q)`-lower order of `f : ℂ → ℂ`. -/
noncomputable def entirePQLowerOrder (p q : ℕ) (f : ℂ → ℂ) : ℝ≥0∞ :=
  liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog (p + 1) (Complex.circleMaxNorm f 0 r) /
    iteratedLog q r)) atTop

/-- Definitional formula for `ValueDistribution.entirePQLowerOrder`. -/
theorem entirePQLowerOrder_def (p q : ℕ) (f : ℂ → ℂ) :
    entirePQLowerOrder p q f =
      liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog (p + 1) (Complex.circleMaxNorm f 0 r) /
        iteratedLog q r)) atTop := by
  rw [entirePQLowerOrder]

/-- The maximum-modulus `(p, q)`-type of `f : ℂ → ℂ` relative to
`ρ = (entirePQOrder p q f).toReal`. Intended for `1 ≤ p`, `1 ≤ q`, and positive finite
`(p, q)`-order `0 < entirePQOrder p q f < ⊤` (since `(⊤ : ℝ≥0∞).toReal = 0` and `0 - 1 = 0`
in `ℕ` produce degenerate values outside that regime). -/
noncomputable def entirePQType (p q : ℕ) (f : ℂ → ℂ) : ℝ≥0∞ :=
  limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (Complex.circleMaxNorm f 0 r) /
    (iteratedLog (q - 1) r) ^ (entirePQOrder p q f).toReal)) atTop

/-- Definitional formula for `ValueDistribution.entirePQType`. -/
theorem entirePQType_def (p q : ℕ) (f : ℂ → ℂ) :
    entirePQType p q f =
      limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (Complex.circleMaxNorm f 0 r) /
        (iteratedLog (q - 1) r) ^ (entirePQOrder p q f).toReal)) atTop := by
  rw [entirePQType]

/-- The maximum-modulus `(p, q)`-lower type of `f : ℂ → ℂ` relative to
`λ = (entirePQLowerOrder p q f).toReal`. Intended for `1 ≤ p`, `1 ≤ q`, and positive finite
`(p, q)`-lower order `0 < entirePQLowerOrder p q f < ⊤` (since `(⊤ : ℝ≥0∞).toReal = 0` and
`0 - 1 = 0` in `ℕ` produce degenerate values outside that regime). -/
noncomputable def entirePQLowerType (p q : ℕ) (f : ℂ → ℂ) : ℝ≥0∞ :=
  liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (Complex.circleMaxNorm f 0 r) /
    (iteratedLog (q - 1) r) ^ (entirePQLowerOrder p q f).toReal)) atTop

/-- Definitional formula for `ValueDistribution.entirePQLowerType`. -/
theorem entirePQLowerType_def (p q : ℕ) (f : ℂ → ℂ) :
    entirePQLowerType p q f =
      liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (Complex.circleMaxNorm f 0 r) /
        (iteratedLog (q - 1) r) ^ (entirePQLowerOrder p q f).toReal)) atTop := by
  rw [entirePQLowerType]

end Definitions

/-! ### Elementary Bridges and Constant Witnesses -/

section ElementaryBridges

/-- `(2, 1)`-order coincides with the hyper-order `ValueDistribution.hyperOrder`. -/
theorem pqOrder_two_one_eq_hyperOrder (f : ℂ → ℂ) : pqOrder 2 1 f = hyperOrder f := by
  rw [pqOrder_def, hyperOrder_def]
  simp_rw [iteratedPosLog_succ, iteratedPosLog_zero, iteratedLog_one]

/-- The `(p, q)`-exponent of convergence of poles never exceeds the `(p, q)`-order. -/
theorem pqPoleExponent_le_pqOrder (p q : ℕ) (f : ℂ → ℂ) :
    pqPoleExponent p q f ≤ pqOrder p q f := by
  rw [pqPoleExponent_def, pqOrder_def]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_iteratedLog_atTop q).eventually_gt_atTop 0] with r hr1 hqr
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hqr.le)
  have hN_nn : 0 ≤ logCounting f ⊤ r := logCounting_nonneg hr1
  have hm_nn : 0 ≤ proximity f ⊤ r := proximity_nonneg (f := f) (a := ⊤) r
  have hle : logCounting f ⊤ r ≤ characteristic f ⊤ r := by
    change logCounting f ⊤ r ≤ proximity f ⊤ r + logCounting f ⊤ r
    linarith
  exact iteratedPosLog_le_iteratedPosLog hN_nn hle

/-- Every constant function `z ↦ c` has `(p, q)`-order `0`. -/
@[simp]
theorem pqOrder_const (p q : ℕ) (c : ℂ) :
    pqOrder p q (fun _ ↦ c) = 0 := by
  rw [pqOrder_def]
  have hlim :
      Tendsto (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (posLog ‖c‖) / iteratedLog q r))
        atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop (tendsto_iteratedLog_atTop q))
  simpa [characteristic_const] using hlim.limsup_eq

/-- Every constant function `z ↦ c` has `(p, q)`-lower order `0`. -/
@[simp]
theorem pqLowerOrder_const (p q : ℕ) (c : ℂ) :
    pqLowerOrder p q (fun _ ↦ c) = 0 := by
  rw [pqLowerOrder_def]
  have hlim :
      Tendsto (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (posLog ‖c‖) / iteratedLog q r))
        atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop (tendsto_iteratedLog_atTop q))
  simpa [characteristic_const] using hlim.liminf_eq

private lemma eventually_posLog_characteristic_exp_le :
    ∀ᶠ r : ℝ in atTop, posLog (characteristic Complex.exp ⊤ r) ≤ 3 * log r := by
  have hord : HasOrderLE Complex.exp 1 := (hasOrderLE_cexp_iff zero_le_one).mpr le_rfl
  obtain ⟨C, _, hC⟩ := (hord 2 (by norm_num)).exists_pos
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hC.bound
  let C₁ := max C 1
  have hC₁ : 1 ≤ C₁ := le_max_right _ _
  filter_upwards [eventually_ge_atTop (max C₁ (max 1 R₀))] with r hr
  have hrC : C₁ ≤ r := (le_max_left _ _).trans hr
  have hr1 : 1 ≤ r := (le_max_left 1 R₀).trans ((le_max_right _ _).trans hr)
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hrR : R₀ ≤ r := (le_max_right 1 R₀).trans ((le_max_right _ _).trans hr)
  have hb := hR₀ r hrR
  rw [Real.norm_of_nonneg (characteristic_nonneg hr1),
    Real.norm_of_nonneg (rpow_nonneg hr0.le _)] at hb
  have hcr : characteristic Complex.exp ⊤ r ≤ C₁ * r ^ (2 : ℝ) :=
    hb.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (rpow_nonneg hr0.le _))
  have hle1 : 1 ≤ C₁ * r ^ (2 : ℝ) :=
    one_le_mul_of_one_le_of_one_le hC₁ (one_le_rpow hr1 (by norm_num))
  have hchar_nn : 0 ≤ characteristic Complex.exp ⊤ r := characteristic_nonneg hr1
  have hpos := posLog_le_posLog (by linarith) hcr
  have hlog : posLog (C₁ * r ^ (2 : ℝ)) = log (C₁ * r ^ (2 : ℝ)) :=
    posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; exact hle1)
  rw [hlog, log_mul (by positivity) (rpow_pos_of_pos hr0 _).ne', log_rpow hr0] at hpos
  have hlogC : log C₁ ≤ log r := log_le_log (by positivity) hrC
  linarith

/-- `(1, 1)` is an index pair for `Complex.exp` (since `Complex.exp` is transcendental and
`0 < pqOrder 1 1 Complex.exp < ⊤`, with no `(p - 1, q - 1)` check at `q = 1`). -/
theorem hasIndexPair_exp_one_one : HasIndexPair 1 1 Complex.exp := by
  have h11_pos : (0 : ℝ≥0∞) < pqOrder 1 1 Complex.exp := by
    rw [pqOrder_def]
    have hlower : ∀ r : ℝ, 1 ≤ r → r / 6 ≤ characteristic Complex.exp ⊤ r := by
      intro r hr
      have hr_pos : 0 < r := zero_lt_one.trans_le hr
      let w : ℂ := ((r / 2 : ℝ) : ℂ)
      have hw_norm : ‖w‖ = r / 2 := by
        simp only [w, Complex.norm_real]
        rw [Real.norm_of_nonneg (by positivity)]
      have hbd := posLog_norm_le_characteristic_of_differentiable Complex.differentiable_exp w
        (R := r) (by rw [hw_norm]; linarith)
      have hratio : (r + ‖w‖) / (r - ‖w‖) = 3 := by
        rw [hw_norm]; field_simp [hr_pos.ne']; ring
      have hfw : ‖Complex.exp w‖ = exp (r / 2) := by
        simp only [w, Complex.norm_exp, Complex.ofReal_re]
      have hpos : posLog ‖Complex.exp w‖ = r / 2 := by
        rw [hfw, posLog_eq_log (by
          rw [abs_of_nonneg (exp_pos _).le]; exact one_le_exp (by positivity)), log_exp]
      rw [hratio, hpos] at hbd
      linarith
    have hlim : Tendsto (fun r : ℝ ↦ log (r / 6) / log r) atTop (𝓝 1) := by
      have h1 : Tendsto (fun r : ℝ ↦ 1 + log (6⁻¹) / log r) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_log_atTop)
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr1
      have hr0 : 0 < r := zero_lt_one.trans hr1
      have hlogr : log r ≠ 0 := (log_pos hr1).ne'
      rw [log_div hr0.ne' (by norm_num), log_inv]
      field_simp [hlogr]; ring
    have hev : ∀ᶠ r : ℝ in atTop,
        ENNReal.ofReal (1 / 2 : ℝ) ≤
          ENNReal.ofReal (iteratedPosLog 1 (characteristic Complex.exp ⊤ r) / iteratedLog 1 r) := by
      filter_upwards [eventually_ge_atTop (6 : ℝ),
        hlim.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with r hr6 hge
      have hr1 : 1 < r := by linarith
      have hr_le : r / 6 ≤ characteristic Complex.exp ⊤ r := hlower r hr1.le
      have hr6_ge1 : 1 ≤ r / 6 := by linarith
      have hlogr_pos : 0 < log r := log_pos hr1
      refine ENNReal.ofReal_le_ofReal (hge.trans ?_)
      rw [iteratedPosLog_one, iteratedLog_one]
      refine div_le_div_of_nonneg_right ?_ hlogr_pos.le
      rw [← posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; exact hr6_ge1)]
      exact posLog_le_posLog (by linarith) hr_le
    exact lt_of_lt_of_le (by norm_num) (le_limsup_of_frequently_le hev.frequently)
  have h11_lt : pqOrder 1 1 Complex.exp < ⊤ := by
    rw [pqOrder_def]
    have hev : ∀ᶠ r : ℝ in atTop,
        ENNReal.ofReal (iteratedPosLog 1 (characteristic Complex.exp ⊤ r) / iteratedLog 1 r) ≤
          ENNReal.ofReal 3 := by
      filter_upwards [eventually_gt_atTop (1 : ℝ),
        eventually_posLog_characteristic_exp_le] with r hr1 hbd
      have hlogr_pos : 0 < log r := log_pos hr1
      rw [iteratedPosLog_one, iteratedLog_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀ hlogr_pos]
      exact hbd
    exact (limsup_le_of_le (by isBoundedDefault) hev).trans_lt ENNReal.ofReal_lt_top
  rw [hasIndexPair_def]
  exact ⟨isTranscendental_exp, le_rfl, le_rfl, by simpa using h11_pos, h11_lt, fun h ↦ by omega⟩

/-- `(2, 1)` is not an index pair for `Complex.exp` (since `pqOrder 2 1 Complex.exp = 0`). -/
theorem not_hasIndexPair_exp_two_one : ¬ HasIndexPair 2 1 Complex.exp := by
  have h21_eq0 : pqOrder 2 1 Complex.exp = 0 := by
    rw [pqOrder_def, ← ENNReal.ofReal_zero]
    have hupper : Tendsto (fun r : ℝ ↦ log (3 * log r) / log r) atTop (𝓝 0) := by
      have h2 : Tendsto (fun r : ℝ ↦ (log 3 + log (log r)) / log r) atTop (𝓝 0) := by
        have ha : Tendsto (fun r : ℝ ↦ log 3 / log r) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_log_atTop
        have hbase : Tendsto (fun x : ℝ ↦ log x / x) atTop (𝓝 0) := by
          simpa [rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
        have hb : Tendsto (fun r : ℝ ↦ log (log r) / log r) atTop (𝓝 0) :=
          hbase.comp tendsto_log_atTop
        simpa [add_div] using ha.add hb
      refine h2.congr' ?_
      filter_upwards [tendsto_log_atTop.eventually_gt_atTop (0 : ℝ)] with r hlogr
      rw [log_mul (by norm_num) hlogr.ne']
    have hlim : Tendsto (fun r : ℝ ↦
        ENNReal.ofReal (iteratedPosLog 2 (characteristic Complex.exp ⊤ r) / iteratedLog 1 r))
        atTop (𝓝 (ENNReal.ofReal 0)) := by
      refine ENNReal.tendsto_ofReal (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds hupper ?_ ?_)
      · filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr1
        rw [iteratedLog_one]
        exact div_nonneg (iteratedPosLog_nonneg (by omega) _) (log_pos hr1).le
      · filter_upwards [eventually_ge_atTop (exp 1),
          eventually_posLog_characteristic_exp_le] with r hr_exp hbd
        have hlogr1 : 1 ≤ log r := by
          simpa [log_exp] using log_le_log (exp_pos _) hr_exp
        have hlogr_pos : 0 < log r := zero_lt_one.trans_le hlogr1
        rw [iteratedPosLog_succ, iteratedPosLog_one, iteratedLog_one]
        refine div_le_div_of_nonneg_right ?_ hlogr_pos.le
        have hpos_nn : 0 ≤ posLog (characteristic Complex.exp ⊤ r) := posLog_nonneg
        have h1 : posLog (posLog (characteristic Complex.exp ⊤ r)) ≤ posLog (3 * log r) :=
          posLog_le_posLog (by linarith) hbd
        have h2 : posLog (3 * log r) = log (3 * log r) :=
          posLog_eq_log (by rw [abs_of_nonneg (by linarith)]; linarith)
        exact h1.trans_eq h2
    exact hlim.limsup_eq
  rw [hasIndexPair_def]
  rintro ⟨_, _, _, hgt, _, _⟩
  simp [h21_eq0] at hgt

/-- `(0, 0)` is not an index pair for `Complex.exp` (since index pairs require `1 ≤ q`). -/
theorem not_hasIndexPair_exp_zero_zero : ¬ HasIndexPair 0 0 Complex.exp := by
  rw [hasIndexPair_def]
  rintro ⟨_, hq, _⟩
  omega

end ElementaryBridges

end ValueDistribution
