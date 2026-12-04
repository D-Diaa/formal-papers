module

public import PaperLib.Probability.Martingale.Superhedging.Supermartingale
public import Mathlib.Data.ENat.Lattice

/-!
# Finite-Maturity Superhedging, Portfolio Aggregation, and Supermartingale Decomposition

This module proves the Finite Maturity Superhedging Lemma, the Portfolio Coordinate Aggregation
Lemma, and the trajectorial Supermartingale Decomposition Theorem under `AssumptionLAE`. It also
exposes the explicit stopping time `decompStopTime`, the aggregated hedging portfolio
`decompPortfolio`, and the nondecreasing compensator `decompCompensator` together with their
stepwise structural bounds required for Doob's supermartingale convergence theorem and
finite-maturity superhedging duality.

## Main declarations

* `PaperLib.ProbabilityTheory.Superhedging.finite_maturity_superhedging`,
  `PaperLib.ProbabilityTheory.Superhedging.finite_maturity_superhedging_of_le`,
  `PaperLib.ProbabilityTheory.Superhedging.finite_maturity_superhedging_of_eq_zero`: finite-maturity
  superhedging bounds under nodewise continuity from below `PropertyL`.
* `PaperLib.ProbabilityTheory.Superhedging.summable_portfolioVal_of_upDown_or_flat`,
  `PaperLib.ProbabilityTheory.Superhedging.summable_abs_portfolio_coord`,
  `PaperLib.ProbabilityTheory.Superhedging.summable_portfolio_coord`,
  `PaperLib.ProbabilityTheory.Superhedging.tsum_portfolioVal_eq`: summability of portfolio wealths
  and
  absolute summability of portfolio coordinates along up-down and zero-increment steps, together
  with termwise aggregation of countable nonnegative portfolio families.
* `PaperLib.ProbabilityTheory.Superhedging.decompBadAt`,
  `PaperLib.ProbabilityTheory.Superhedging.decompStopTime`,
  `PaperLib.ProbabilityTheory.Superhedging.isStoppingTime_decompStopTime`,
  `PaperLib.ProbabilityTheory.Superhedging.one_le_decompStopTime`,
  `PaperLib.ProbabilityTheory.Superhedging.isNullSet_decompStopTime_lt_top`: stopping time `τ^#`
  detecting
  failure of `PropertyL`, failure of the one-step supermartingale inequality, or nonzero-step
  type I arbitrage transitions.
* `PaperLib.ProbabilityTheory.Superhedging.decompPortfolio`,
  `PaperLib.ProbabilityTheory.Superhedging.decompCompensator`,
  `PaperLib.ProbabilityTheory.Superhedging.decompPortfolio_step_bound`,
  `PaperLib.ProbabilityTheory.Superhedging.isSupermartingale_of_decomposition`,
  `PaperLib.ProbabilityTheory.Superhedging.supermartingale_decomposition_iff`: constructive hedging
  portfolio, nondecreasing compensator, and the characterization of real-valued trajectorial
  supermartingales up to `δ`-errors and an `Ī`-null set.
-/

public section

open scoped NNReal ENNReal BigOperators Topology
open Filter Set

namespace PaperLib.ProbabilityTheory.Superhedging

/-! ### Finite-maturity superhedging lemma -/

lemma portfolioVal_truncate_min (V0 : ℝ) (H0 : ℕ → (ℕ → ℝ) → ℝ) {j nf : ℕ} (hj : j ≤ nf)
    (n0 : ℕ) (T : ℕ → ℝ) :
    portfolioVal V0 (fun i U ↦ if i < max j n0 then H0 i U else 0) j nf T =
      portfolioVal V0 H0 j (min nf n0) T := by
  by_cases hle : nf ≤ n0
  · have hmin : min nf n0 = nf := min_eq_left hle
    have hmax : max j n0 = n0 := max_eq_right (hj.trans hle)
    rw [hmin, portfolioVal_def, portfolioVal_def]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hmax, ite_eq_left ((Finset.mem_Ico.mp hi).2.trans_le hle)]
  · have hlt : n0 < nf := lt_of_not_ge hle
    have hmin : min nf n0 = n0 := min_eq_right hlt.le
    have hmax_le : max j n0 ≤ nf := max_le hj hlt.le
    rw [hmin, portfolioVal_truncate_max V0 H0 hmax_le T]

/-- Finite-maturity superhedging lemma: if `f : (ℕ → ℝ) → ℝ` has maturity `nf ≥ j`, node `(S, nf)`
satisfies `PropertyL 𝒮 S nf`, and `f` is superhedged on `condSpace 𝒮 S j` by an elementary
portfolio `(V0, H0)` at horizon `n0` plus a countable series of asymptotic lower limits of
nonnegative conditional portfolios `(V m, H m)`, then on `condSpace 𝒮 S nf`, `f` is bounded above
by `Π_{j, min nf n0}^{V0, H0}` plus the series of time-`nf` portfolio values `Π_{j, nf}^{V m, H m}`.
-/
theorem finite_maturity_superhedging {𝒮 : TrajectorySpace} {f : (ℕ → ℝ) → ℝ} {j nf n0 : ℕ}
    {S : ℕ → ℝ} (hf : HasMaturity 𝒮 nf f) (hj : j ≤ nf) (hS : S ∈ 𝒮) (hL : PropertyL 𝒮 S nf)
    {V0 : ℝ} {H0 : ℕ → (ℕ → ℝ) → ℝ} {V : ℕ → ℝ} {H : ℕ → ℕ → (ℕ → ℝ) → ℝ}
    (hcp0 : IsCondPortfolio 𝒮 S j H0)
    (hnp : ∀ m, IsNonnegCondPortfolio 𝒮 S j (V m) (H m))
    (hcov : ∀ T ∈ condSpace 𝒮 S j,
      (f T : EReal) ≤ upperAdd (portfolioVal V0 H0 j n0 T : EReal)
        (nonnegSeries (fun m ↦ liminfPortfolio (V m) (H m) j T))) :
    ∀ T ∈ condSpace 𝒮 S nf,
      (f T : EReal) ≤ upperAdd (portfolioVal V0 H0 j (min nf n0) T : EReal)
        (nonnegSeries (fun m ↦ (portfolioVal (V m) (H m) j nf T : EReal))) := by
  let H0' : ℕ → (ℕ → ℝ) → ℝ := fun i U ↦ if i < max j n0 then H0 i U else 0
  let n_max : ℕ := max nf (max j n0)
  have hS_j : S ∈ condSpace 𝒮 S j := self_mem_condSpace hS j
  let U0 : ℝ := -f S + portfolioVal V0 H0' j nf S
  let Um : ℕ → ℝ := fun m ↦ portfolioVal (V m) (H m) j nf S
  have hcp0_nf : IsCondPortfolio 𝒮 S nf H0' := (hcp0.truncate (max j n0)).mono hj hS_j
  have hnp_nf : ∀ m, IsNonnegCondPortfolio 𝒮 S nf (Um m) (H m) :=
    fun m ↦ (hnp m).shift hj hS_j
  have hdom : ∀ W ∈ condSpace 𝒮 S nf,
      (portfolioVal (-U0) (fun i Z ↦ -H0' i Z) nf n_max W : EReal) ≤
        nonnegSeries (fun m ↦ liminfPortfolio (Um m) (H m) nf W) := by
    intro W hW
    have hW_j : W ∈ condSpace 𝒮 S j := condSpace_mono hj hW
    have hfW : f W = f S := hf S hS W hW
    have hv0_eq : portfolioVal V0 H0' j nf S = portfolioVal V0 H0' j nf W :=
      portfolioVal_congr_on_condSpace (hcp0.truncate (max j n0)) V0 hS_j hW_j
        (fun k hk ↦ (hW.2 k hk).symm)
    have hval0 : portfolioVal (-U0) (fun i Z ↦ -H0' i Z) nf n_max W =
        f W - portfolioVal V0 H0 j n0 W := by
      have hu0 : portfolioVal U0 H0' nf n_max W = -f W + portfolioVal V0 H0 j n0 W := by
        calc
          portfolioVal U0 H0' nf n_max W =
              -f S + portfolioVal (portfolioVal V0 H0' j nf W) H0' nf n_max W := by
            rw [portfolioVal_def, portfolioVal_def]
            dsimp only [U0]
            rw [hv0_eq, add_assoc]
          _ = -f S + portfolioVal V0 H0' j n_max W := by
            rw [← portfolioVal_split V0 H0' hj (le_max_left nf (max j n0)) W]
          _ = -f W + portfolioVal V0 H0 j n0 W := by
            rw [hfW, portfolioVal_truncate_max V0 H0 (le_max_right nf (max j n0)) W]
      rw [portfolioVal_neg, hu0]
      ring
    have hlim_eq : (fun m ↦ liminfPortfolio (Um m) (H m) nf W) =
        fun m ↦ liminfPortfolio (V m) (H m) j W := by
      ext m
      have hvm : Um m = portfolioVal (V m) (H m) j nf W :=
        portfolioVal_congr_on_condSpace (hnp m).1 (V m) hS_j hW_j
          (fun k hk ↦ (hW.2 k hk).symm)
      rw [hvm, ← liminfPortfolio_shift (V m) (H m) hj W]
    rw [hval0, hlim_eq]
    have hc := hcov W hW_j
    induction hser : nonnegSeries (fun m ↦ liminfPortfolio (V m) (H m) j W) with
    | bot => exact absurd (hser ▸ nonnegSeries_nonneg _) (not_le_of_gt EReal.bot_lt_zero)
    | top => exact le_top
    | coe x =>
      rw [hser, upperAdd_coe, EReal.coe_le_coe_iff] at hc
      rw [EReal.coe_le_coe_iff]
      linarith
  have hv := hL (-U0) (fun i Z ↦ -H0' i Z) n_max Um H hcp0_nf.neg hnp_nf hdom
  have hS_bound : (f S : EReal) ≤
      upperAdd (portfolioVal V0 H0 j (min nf n0) S : EReal)
        (nonnegSeries (fun m ↦ (Um m : EReal))) := by
    have hv' : ((f S - portfolioVal V0 H0 j (min nf n0) S : ℝ) : EReal) ≤
        nonnegSeries (fun m ↦ (Um m : EReal)) := by
      have hu : -U0 = f S - portfolioVal V0 H0 j (min nf n0) S := by
        dsimp only [U0]
        rw [portfolioVal_truncate_min V0 H0 hj n0 S]
        ring
      rwa [hu] at hv
    induction hser : nonnegSeries (fun m ↦ (Um m : EReal)) with
    | bot => exact absurd (hser ▸ nonnegSeries_nonneg _) (not_le_of_gt EReal.bot_lt_zero)
    | top => simp
    | coe x =>
      rw [hser, EReal.coe_le_coe_iff] at hv'
      rw [upperAdd_coe, EReal.coe_le_coe_iff]
      linarith
  intro T hT
  have hT_j : T ∈ condSpace 𝒮 S j := condSpace_mono hj hT
  have hfT : f T = f S := hf S hS T hT
  have hv0_T : portfolioVal V0 H0 j (min nf n0) T = portfolioVal V0 H0 j (min nf n0) S :=
    portfolioVal_congr_on_condSpace hcp0 V0 hT_j hS_j
      (fun k hk ↦ hT.2 k (hk.trans (min_le_left nf n0)))
  have hvm_T : (fun m ↦ (portfolioVal (V m) (H m) j nf T : EReal)) =
      fun m ↦ (Um m : EReal) := by
    ext m
    exact congr_arg Real.toEReal
      (portfolioVal_congr_on_condSpace (hnp m).1 (V m) hT_j hS_j hT.2)
  rwa [hfT, hv0_T, hvm_T]

/-- Finite-maturity superhedging bound when `nf ≤ n0`. -/
theorem finite_maturity_superhedging_of_le {𝒮 : TrajectorySpace} {f : (ℕ → ℝ) → ℝ} {j nf n0 : ℕ}
    {S : ℕ → ℝ} (hf : HasMaturity 𝒮 nf f) (hj : j ≤ nf) (hn : nf ≤ n0) (hS : S ∈ 𝒮)
    (hL : PropertyL 𝒮 S nf) {V0 : ℝ} {H0 : ℕ → (ℕ → ℝ) → ℝ} {V : ℕ → ℝ}
    {H : ℕ → ℕ → (ℕ → ℝ) → ℝ} (hcp0 : IsCondPortfolio 𝒮 S j H0)
    (hnp : ∀ m, IsNonnegCondPortfolio 𝒮 S j (V m) (H m))
    (hcov : ∀ T ∈ condSpace 𝒮 S j,
      (f T : EReal) ≤ upperAdd (portfolioVal V0 H0 j n0 T : EReal)
        (nonnegSeries (fun m ↦ liminfPortfolio (V m) (H m) j T))) :
    ∀ T ∈ condSpace 𝒮 S nf,
      (f T : EReal) ≤ upperAdd (portfolioVal V0 H0 j nf T : EReal)
        (nonnegSeries (fun m ↦ (portfolioVal (V m) (H m) j nf T : EReal))) := by
  have h := finite_maturity_superhedging hf hj hS hL hcp0 hnp hcov
  rwa [min_eq_left hn] at h

/-- Finite-maturity superhedging bound when `H0` is zero-extended past `n0` on
`condSpace 𝒮 S j`. -/
theorem finite_maturity_superhedging_of_eq_zero {𝒮 : TrajectorySpace} {f : (ℕ → ℝ) → ℝ}
    {j nf n0 : ℕ} {S : ℕ → ℝ} (hf : HasMaturity 𝒮 nf f) (hj : j ≤ nf) (hS : S ∈ 𝒮)
    (hL : PropertyL 𝒮 S nf) {V0 : ℝ} {H0 : ℕ → (ℕ → ℝ) → ℝ} {V : ℕ → ℝ}
    {H : ℕ → ℕ → (ℕ → ℝ) → ℝ} (hcp0 : IsCondPortfolio 𝒮 S j H0)
    (hz : ∀ i ≥ n0, ∀ T ∈ condSpace 𝒮 S j, H0 i T = 0)
    (hnp : ∀ m, IsNonnegCondPortfolio 𝒮 S j (V m) (H m))
    (hcov : ∀ T ∈ condSpace 𝒮 S j,
      (f T : EReal) ≤ upperAdd (portfolioVal V0 H0 j n0 T : EReal)
        (nonnegSeries (fun m ↦ liminfPortfolio (V m) (H m) j T))) :
    ∀ T ∈ condSpace 𝒮 S nf,
      (f T : EReal) ≤ upperAdd (portfolioVal V0 H0 j nf T : EReal)
        (nonnegSeries (fun m ↦ (portfolioVal (V m) (H m) j nf T : EReal))) := by
  intro T hT
  have hT_j : T ∈ condSpace 𝒮 S j := condSpace_mono hj hT
  have heq : portfolioVal V0 H0 j (min nf n0) T = portfolioVal V0 H0 j nf T := by
    by_cases hle : nf ≤ n0
    · rw [min_eq_left hle]
    · have hlt : n0 < nf := lt_of_not_ge hle
      rw [min_eq_right hlt.le]
      by_cases hjn : j ≤ n0
      · symm
        rw [portfolioVal_split V0 H0 hjn hlt.le T, portfolioVal_def]
        have htail : ∑ i ∈ Finset.Ico n0 nf, H0 i T * delta T i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            rw [hz i (Finset.mem_Ico.mp hi).1 T hT_j, zero_mul]
        rw [htail, add_zero]
      · rw [portfolioVal_of_le V0 H0 (le_of_not_ge hjn) T, portfolioVal_def]
        have htail : ∑ i ∈ Finset.Ico j nf, H0 i T * delta T i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            rw [hz i ((le_of_not_ge hjn).trans (Finset.mem_Ico.mp hi).1) T hT_j, zero_mul]
        rw [htail, add_zero]
  rw [← heq]
  exact finite_maturity_superhedging hf hj hS hL hcp0 hnp hcov T hT

/-! ### Portfolio coordinate aggregation lemma -/

lemma summable_abs_portfolio_coord_of_summable_val {𝒮 : TrajectorySpace} {S T : ℕ → ℝ} {j k : ℕ}
    {V : ℕ → ℝ} {H : ℕ → ℕ → (ℕ → ℝ) → ℝ}
    (hnp : ∀ m, IsNonnegCondPortfolio 𝒮 S j (V m) (H m)) (hjk : j ≤ k)
    (hT : T ∈ condSpace 𝒮 S j) (hw : Summable (fun m ↦ portfolioVal (V m) (H m) j k T))
    (hud : IsUpDownNode 𝒮 T k) :
    Summable (fun m ↦ |H m k T|) := by
  rw [isUpDownNode_def] at hud
  rcases hud with ⟨_, ⟨T_pos, hT_pos, hpos⟩, ⟨T_neg, hT_neg, hneg⟩⟩
  have hsub : condSpace 𝒮 T k ⊆ condSpace 𝒮 S j :=
    (condSpace_mono hjk).trans_eq (condSpace_eq_of_mem hT)
  have hT_pos_j : T_pos ∈ condSpace 𝒮 S j := hsub hT_pos
  have hT_neg_j : T_neg ∈ condSpace 𝒮 S j := hsub hT_neg
  let C : ℝ := max (delta T_pos k)⁻¹ (-delta T_neg k)⁻¹
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun m ↦ ?_) (hw.mul_left C)
  let wm : ℝ := portfolioVal (V m) (H m) j k T
  have hwm_nonneg : 0 ≤ wm := (hnp m).2.2 k hjk T hT
  have hval_pos : portfolioVal (V m) (H m) j (k + 1) T_pos = wm + H m k T * delta T_pos k := by
    rw [portfolioVal_succ _ _ hjk T_pos,
      portfolioVal_congr_on_condSpace (hnp m).1 (V m) hT_pos_j hT hT_pos.2,
      (hnp m).1 k hjk T_pos hT_pos_j T hT hT_pos.2]
  have hval_neg : portfolioVal (V m) (H m) j (k + 1) T_neg = wm + H m k T * delta T_neg k := by
    rw [portfolioVal_succ _ _ hjk T_neg,
      portfolioVal_congr_on_condSpace (hnp m).1 (V m) hT_neg_j hT hT_neg.2,
      (hnp m).1 k hjk T_neg hT_neg_j T hT hT_neg.2]
  have hge_pos : 0 ≤ wm + H m k T * delta T_pos k :=
    hval_pos ▸ (hnp m).2.2 (k + 1) (hjk.trans (Nat.le_succ k)) T_pos hT_pos_j
  have hge_neg : 0 ≤ wm + H m k T * delta T_neg k :=
    hval_neg ▸ (hnp m).2.2 (k + 1) (hjk.trans (Nat.le_succ k)) T_neg hT_neg_j
  have hbound_low : -H m k T ≤ (delta T_pos k)⁻¹ * wm := by
    have h1 : (-H m k T) * delta T_pos k ≤ wm := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpos.le)
    rwa [← mul_assoc, mul_comm (delta T_pos k)⁻¹, mul_assoc, inv_mul_cancel₀ hpos.ne',
      mul_one] at h2
  have hneg_pos : 0 < -delta T_neg k := neg_pos.mpr hneg
  have hbound_high : H m k T ≤ (-delta T_neg k)⁻¹ * wm := by
    have h1 : H m k T * (-delta T_neg k) ≤ wm := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hneg_pos.le)
    rwa [← mul_assoc, mul_comm (-delta T_neg k)⁻¹, mul_assoc, inv_mul_cancel₀ hneg_pos.ne',
      mul_one] at h2
  rw [abs_le]
  constructor
  · have hle : (delta T_pos k)⁻¹ * wm ≤ C * wm :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hwm_nonneg
    linarith
  · exact hbound_high.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hwm_nonneg)

/-- Portfolio wealth aggregation lemma: if `(V m, H m)` is a sequence of nonnegative conditional
portfolios at `(S, j)` with `Summable V`, and a trajectory `T ∈ condSpace 𝒮 S j` traverses only
up-down or zero-increment steps on `[j, k)`, then `m ↦ portfolioVal (V m) (H m) j k T` is summable.
-/
theorem summable_portfolioVal_of_upDown_or_flat {𝒮 : TrajectorySpace} {S T : ℕ → ℝ} {j k : ℕ}
    {V : ℕ → ℝ} {H : ℕ → ℕ → (ℕ → ℝ) → ℝ}
    (hnp : ∀ m, IsNonnegCondPortfolio 𝒮 S j (V m) (H m)) (hV : Summable V) (hjk : j ≤ k)
    (hT : T ∈ condSpace 𝒮 S j)
    (hpath : ∀ p, j ≤ p → p < k → IsUpDownNode 𝒮 T p ∨ delta T p = 0) :
    Summable (fun m ↦ portfolioVal (V m) (H m) j k T) := by
  induction k, hjk using Nat.le_induction with
  | base => simpa using hV
  | succ r hjr ih =>
    have hw_r : Summable (fun m ↦ portfolioVal (V m) (H m) j r T) :=
      ih fun p hjp hpr ↦ hpath p hjp (hpr.trans (Nat.lt_succ_self r))
    have hfun : (fun m ↦ portfolioVal (V m) (H m) j (r + 1) T) =
        fun m ↦ portfolioVal (V m) (H m) j r T + H m r T * delta T r := by
      ext m
      exact portfolioVal_succ (V m) (H m) hjr T
    rw [hfun]
    rcases hpath r hjr (Nat.lt_succ_self r) with hud | hzero
    · have hH : Summable (fun m ↦ H m r T) :=
        (summable_abs_portfolio_coord_of_summable_val hnp hjr hT hw_r hud).of_abs
      exact hw_r.add (hH.mul_right (delta T r))
    · simpa [hzero] using hw_r

/-- Absolute summability of portfolio coordinates at an up-down node reached along up-down or
zero-increment steps. -/
theorem summable_abs_portfolio_coord {𝒮 : TrajectorySpace} {S T : ℕ → ℝ} {j k : ℕ}
    {V : ℕ → ℝ} {H : ℕ → ℕ → (ℕ → ℝ) → ℝ}
    (hnp : ∀ m, IsNonnegCondPortfolio 𝒮 S j (V m) (H m)) (hV : Summable V) (hjk : j ≤ k)
    (hT : T ∈ condSpace 𝒮 S j) (hud : IsUpDownNode 𝒮 T k)
    (hpath : ∀ p, j ≤ p → p < k → IsUpDownNode 𝒮 T p ∨ delta T p = 0) :
    Summable (fun m ↦ |H m k T|) :=
  summable_abs_portfolio_coord_of_summable_val hnp hjk hT
    (summable_portfolioVal_of_upDown_or_flat hnp hV hjk hT hpath) hud

/-- Summability in `ℝ` of portfolio coordinates `m ↦ H m k T` at an up-down node `(T, k)` reached
from `(S, j)` along up-down or zero-increment steps. -/
theorem summable_portfolio_coord {𝒮 : TrajectorySpace} {S T : ℕ → ℝ} {j k : ℕ}
    {V : ℕ → ℝ} {H : ℕ → ℕ → (ℕ → ℝ) → ℝ}
    (hnp : ∀ m, IsNonnegCondPortfolio 𝒮 S j (V m) (H m)) (hV : Summable V) (hjk : j ≤ k)
    (hT : T ∈ condSpace 𝒮 S j) (hud : IsUpDownNode 𝒮 T k)
    (hpath : ∀ p, j ≤ p → p < k → IsUpDownNode 𝒮 T p ∨ delta T p = 0) :
    Summable (fun m ↦ H m k T) :=
  (summable_abs_portfolio_coord hnp hV hjk hT hud hpath).of_abs

lemma isCondPortfolio_tsum {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ}
    {H : ℕ → ℕ → (ℕ → ℝ) → ℝ} (hH : ∀ m, IsCondPortfolio 𝒮 S j (H m)) :
    IsCondPortfolio 𝒮 S j (fun i U ↦ ∑' m, H m i U) := by
  rw [isCondPortfolio_def]
  intro i hi T hT U hU hTU
  have hfun : (fun m ↦ H m i T) = fun m ↦ H m i U := by
    ext m
    exact hH m i hi T hT U hU hTU
  rw [hfun]

/-- Termwise aggregation identity: along any trajectory `T ∈ condSpace 𝒮 S j` traversing only
up-down or zero-increment steps on `[j, n)`, the series of portfolio wealths equals the wealth of
the aggregated portfolio `(∑' m, V m, fun i U ↦ ∑' m, H m i U)`. -/
theorem tsum_portfolioVal_eq {𝒮 : TrajectorySpace} {S T : ℕ → ℝ} {j n : ℕ}
    {V : ℕ → ℝ} {H : ℕ → ℕ → (ℕ → ℝ) → ℝ}
    (hnp : ∀ m, IsNonnegCondPortfolio 𝒮 S j (V m) (H m)) (hV : Summable V) (hjn : j ≤ n)
    (hT : T ∈ condSpace 𝒮 S j)
    (hpath : ∀ p, j ≤ p → p < n → IsUpDownNode 𝒮 T p ∨ delta T p = 0) :
    (∑' m, portfolioVal (V m) (H m) j n T) =
      portfolioVal (∑' m, V m) (fun i U ↦ ∑' m, H m i U) j n T := by
  induction n, hjn using Nat.le_induction with
  | base => simp
  | succ k hjk ih =>
    have hpath_k : ∀ p, j ≤ p → p < k → IsUpDownNode 𝒮 T p ∨ delta T p = 0 :=
      fun p hjp hpk ↦ hpath p hjp (hpk.trans (Nat.lt_succ_self k))
    have hw_k : Summable (fun m ↦ portfolioVal (V m) (H m) j k T) :=
      summable_portfolioVal_of_upDown_or_flat hnp hV hjk hT hpath_k
    have hfun : (fun m ↦ portfolioVal (V m) (H m) j (k + 1) T) =
        fun m ↦ portfolioVal (V m) (H m) j k T + H m k T * delta T k := by
      ext m
      exact portfolioVal_succ (V m) (H m) hjk T
    rw [hfun, portfolioVal_succ _ _ hjk T, ← ih hpath_k]
    rcases hpath k hjk (Nat.lt_succ_self k) with hud | hzero
    · have hH : Summable (fun m ↦ H m k T) :=
        summable_portfolio_coord hnp hV hjk hT hud hpath_k
      rw [hw_k.tsum_add (hH.mul_right (delta T k)), tsum_mul_right]
    · simp [hzero]

lemma upDown_or_delta_eq_zero_of_notMem_arbNodeSet {𝒮 : TrajectorySpace} {S T : ℕ → ℝ} {j : ℕ}
    (hT : T ∈ condSpace 𝒮 S j) (hna : T ∉ arbNodeSet 𝒮 S j) {p : ℕ} (hjp : j ≤ p) :
    IsUpDownNode 𝒮 T p ∨ delta T p = 0 := by
  rcases node_four_way_classification hT.1 p with hud | hfl | hI | hII
  · exact Or.inl hud
  · rw [isFlatNode_def] at hfl
    exact Or.inr (hfl.2 T (self_mem_condSpace hT.1 p))
  · by_cases hd : delta T p = 0
    · exact Or.inr hd
    · exfalso
      apply hna
      rw [arbNodeSet_def]
      refine ⟨?_, hT⟩
      rw [arbTailSet_def, mem_iUnion₂]
      refine ⟨p, hjp, ?_⟩
      rw [arbStepSet_def]
      rw [isTypeIArbitrageNode_def] at hI
      exact ⟨hT.1, hI.1, hd⟩
  · exfalso
    apply hna
    rw [arbNodeSet_def]
    refine ⟨?_, hT⟩
    rw [arbTailSet_def, mem_iUnion₂]
    exact ⟨p, hjp, condSpace_subset_arbStepSet_of_typeII hII (self_mem_condSpace hT.1 p)⟩

/-! ### Constructive stopping time `τ^#` and supermartingale decomposition -/

/-- Bad-node predicate at time `m` along `S` in the supermartingale decomposition: failure of
`PropertyL 𝒮 S m`, failure of `σ̄_m f_{m + 1}(S) ≤ f_m(S)`, or a nonzero-increment type I arbitrage
transition at `m - 1`. -/
@[expose] def decompBadAt (𝒮 : TrajectorySpace) (f : ℕ → (ℕ → ℝ) → ℝ) (S : ℕ → ℝ) (m : ℕ) : Prop :=
  ¬ PropertyL 𝒮 S m ∨
    (f m S : EReal) < overlineSigma 𝒮 m (fun T ↦ (f (m + 1) T : EReal)) S ∨
    (∃ p : ℕ, m = p + 1 ∧ IsTypeIArbitrageNode 𝒮 S p ∧ delta S p ≠ 0)

lemma decompBadAt_def (𝒮 : TrajectorySpace) (f : ℕ → (ℕ → ℝ) → ℝ) (S : ℕ → ℝ) (m : ℕ) :
    decompBadAt 𝒮 f S m ↔
      ¬ PropertyL 𝒮 S m ∨
        (f m S : EReal) < overlineSigma 𝒮 m (fun T ↦ (f (m + 1) T : EReal)) S ∨
        (∃ p : ℕ, m = p + 1 ∧ IsTypeIArbitrageNode 𝒮 S p ∧ delta S p ≠ 0) := Iff.rfl

/-- Constructive stopping time `τ^#(S) = inf {m ≥ 0 | decompBadAt 𝒮 f S m}` in `ℕ∞` for the
supermartingale decomposition of `f`. -/
noncomputable def decompStopTime (𝒮 : TrajectorySpace) (f : ℕ → (ℕ → ℝ) → ℝ) (S : ℕ → ℝ) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ m : ℕ, k = (m : ℕ∞) ∧ decompBadAt 𝒮 f S m}

lemma decompStopTime_def (𝒮 : TrajectorySpace) (f : ℕ → (ℕ → ℝ) → ℝ) (S : ℕ → ℝ) :
    decompStopTime 𝒮 f S = sInf {k : ℕ∞ | ∃ m : ℕ, k = (m : ℕ∞) ∧ decompBadAt 𝒮 f S m} := by rfl

lemma decompBadAt_congr {𝒮 : TrajectorySpace} {f : ℕ → (ℕ → ℝ) → ℝ}
    (hf : IsNonAnticipativeSeq 𝒮 f) {S T : ℕ → ℝ} {m : ℕ} (hS : S ∈ 𝒮)
    (hT : T ∈ condSpace 𝒮 S m) :
    decompBadAt 𝒮 f T m ↔ decompBadAt 𝒮 f S m := by
  rw [decompBadAt_def, decompBadAt_def, propertyL_iff_of_mem_condSpace hT,
    overlineSigma_eq_of_mem_condSpace hT, hf m S hS T hT]
  refine or_congr Iff.rfl (or_congr Iff.rfl ⟨?_, ?_⟩)
  · rintro ⟨p, rfl, hI, hd⟩
    have hTp : T ∈ condSpace 𝒮 S p := condSpace_mono (Nat.le_succ p) hT
    have hdel : delta T p = delta S p := by
      rw [delta_def, delta_def, hT.2 (p + 1) le_rfl, hT.2 p (Nat.le_succ p)]
    exact ⟨p, rfl, (isTypeIArbitrageNode_congr hTp hS).mp hI, hdel ▸ hd⟩
  · rintro ⟨p, rfl, hI, hd⟩
    have hTp : T ∈ condSpace 𝒮 S p := condSpace_mono (Nat.le_succ p) hT
    have hdel : delta T p = delta S p := by
      rw [delta_def, delta_def, hT.2 (p + 1) le_rfl, hT.2 p (Nat.le_succ p)]
    exact ⟨p, rfl, (isTypeIArbitrageNode_congr hTp hS).mpr hI, hdel.symm ▸ hd⟩

lemma decompStopTime_le_natCast {𝒮 : TrajectorySpace} {f : ℕ → (ℕ → ℝ) → ℝ} {S : ℕ → ℝ}
    {m : ℕ} (hbad : decompBadAt 𝒮 f S m) :
    decompStopTime 𝒮 f S ≤ (m : ℕ∞) :=
  sInf_le ⟨m, rfl, hbad⟩

lemma not_decompBadAt_of_lt_decompStopTime {𝒮 : TrajectorySpace} {f : ℕ → (ℕ → ℝ) → ℝ}
    {S : ℕ → ℝ} {m : ℕ} (hlt : (m : ℕ∞) < decompStopTime 𝒮 f S) :
    ¬ decompBadAt 𝒮 f S m :=
  fun hbad ↦ not_le_of_gt hlt (decompStopTime_le_natCast hbad)

lemma propertyL_of_lt_decompStopTime {𝒮 : TrajectorySpace} {f : ℕ → (ℕ → ℝ) → ℝ}
    {S : ℕ → ℝ} {j : ℕ} (hlt : (j : ℕ∞) < decompStopTime 𝒮 f S) :
    PropertyL 𝒮 S j := by
  by_contra hnL
  exact not_decompBadAt_of_lt_decompStopTime hlt (Or.inl hnL)

lemma overlineSigma_le_of_lt_decompStopTime {𝒮 : TrajectorySpace} {f : ℕ → (ℕ → ℝ) → ℝ}
    {S : ℕ → ℝ} {j : ℕ} (hlt : (j : ℕ∞) < decompStopTime 𝒮 f S) :
    overlineSigma 𝒮 j (fun T ↦ (f (j + 1) T : EReal)) S ≤ (f j S : EReal) := by
  by_contra hnle
  exact not_decompBadAt_of_lt_decompStopTime hlt (Or.inr (Or.inl (lt_of_not_ge hnle)))

/-- When `f` is non-anticipative, `decompStopTime 𝒮 f` is a trajectory-based stopping time on
`𝒮`. -/
theorem isStoppingTime_decompStopTime {𝒮 : TrajectorySpace} {f : ℕ → (ℕ → ℝ) → ℝ}
    (hf : IsNonAnticipativeSeq 𝒮 f) :
    IsStoppingTime 𝒮 (decompStopTime 𝒮 f) := by
  rw [isStoppingTime_def]
  intro S hS S' hS' hagree
  induction hval : decompStopTime 𝒮 f S with
  | top =>
    have heq : S = S' := by
      ext k
      exact hagree k (hval ▸ le_top)
    rw [← hval, heq]
  | coe n =>
    have hlt_succ : decompStopTime 𝒮 f S < ((n + 1 : ℕ) : ℕ∞) := by
      rw [hval, ENat.natCast_lt_natCast]
      exact Nat.lt_succ_self n
    rw [decompStopTime_def, sInf_lt_iff] at hlt_succ
    rcases hlt_succ with ⟨_, ⟨m, rfl, hbad_m⟩, hm_lt⟩
    have hm_le : m ≤ n := Nat.lt_succ_iff.mp (ENat.natCast_lt_natCast.mp hm_lt)
    have hn_le_m : n ≤ m := by
      have hle := decompStopTime_le_natCast hbad_m
      rwa [hval, ENat.natCast_le_natCast] at hle
    have hbad_n : decompBadAt 𝒮 f S n := le_antisymm hm_le hn_le_m ▸ hbad_m
    have hS'_mem : S' ∈ condSpace 𝒮 S n :=
      ⟨hS', fun k hk ↦ (hagree k (hval ▸ ENat.natCast_le_natCast.mpr hk)).symm⟩
    have hbad_S' : decompBadAt 𝒮 f S' n := (decompBadAt_congr hf hS hS'_mem).mpr hbad_n
    refine le_antisymm ?_ (decompStopTime_le_natCast hbad_S')
    rw [decompStopTime_def]
    refine le_sInf ?_
    rintro _ ⟨r, rfl, hbad_r⟩
    by_contra hlt_r
    have hr_lt_n : r < n := ENat.natCast_lt_natCast.mp (lt_of_not_ge hlt_r)
    have hS'_r : S' ∈ condSpace 𝒮 S r := condSpace_mono hr_lt_n.le hS'_mem
    have hbad_Sr : decompBadAt 𝒮 f S r := (decompBadAt_congr hf hS hS'_r).mp hbad_r
    have hle_r := decompStopTime_le_natCast hbad_Sr
    rw [hval, ENat.natCast_le_natCast] at hle_r
    exact not_lt_of_ge hle_r hr_lt_n

/-- Under `AssumptionLAE 𝒮`, for any real-valued supermartingale `f`, `1 ≤ decompStopTime 𝒮 f S`
holds for every trajectory `S ∈ 𝒮`. -/
theorem one_le_decompStopTime {𝒮 : TrajectorySpace} (hLAE : AssumptionLAE 𝒮)
    {f : ℕ → (ℕ → ℝ) → ℝ} (hf : IsSupermartingale 𝒮 (fun j S ↦ (f j S : EReal)))
    {S : ℕ → ℝ} (hS : S ∈ 𝒮) :
    (1 : ℕ∞) ≤ decompStopTime 𝒮 f S := by
  rw [assumptionLAE_def] at hLAE
  rw [isSupermartingale_def] at hf
  have hex0 : ∃ S₀ ∈ 𝒮, overlineSigma 𝒮 0 (fun T ↦ (f 1 T : EReal)) S₀ ≤ (f 0 S₀ : EReal) := by
    by_contra hnone
    push Not at hnone
    refine not_isNullSet_carrier_of_propertyL0 hLAE.1 (isNullSet_subset ?_ (hf.2 0))
    rintro T ⟨hT, _⟩
    exact ⟨hT, not_le_of_gt (hnone T hT)⟩
  rcases hex0 with ⟨S₀, hS₀, hle0⟩
  have hL_S0 : PropertyL 𝒮 S 0 := (propertyL_zero_iff hS).mpr hLAE.1
  have hsig_S0 : overlineSigma 𝒮 0 (fun T ↦ (f 1 T : EReal)) S ≤ (f 0 S : EReal) := by
    have hS0_mem : S₀ ∈ condSpace 𝒮 S 0 := by
      rw [condSpace_zero hS]
      exact hS₀
    have hf0_eq : (f 0 S₀ : EReal) = (f 0 S : EReal) := hf.1 0 S hS S₀ hS0_mem
    rwa [overlineSigma_zero_eq hS₀, ← overlineSigma_zero_eq hS, hf0_eq] at hle0
  have hnot0 : ¬ decompBadAt 𝒮 f S 0 := by
    rw [decompBadAt_def]
    rintro (hnL | hlt | ⟨p, hp, _⟩)
    · exact hnL hL_S0
    · exact not_lt_of_ge hsig_S0 hlt
    · exact Nat.succ_ne_zero p hp.symm
  rw [decompStopTime_def]
  refine le_sInf ?_
  rintro _ ⟨m, rfl, hbad_m⟩
  rcases m with _ | m
  · exact absurd hbad_m hnot0
  · exact ENat.natCast_le_natCast.mpr (Nat.succ_pos m)

/-- Under `AssumptionLAE 𝒮`, for any real-valued supermartingale `f`, the set of trajectories in
`𝒮` where `decompStopTime 𝒮 f S < ⊤` is an `Ī`-null set. -/
theorem isNullSet_decompStopTime_lt_top {𝒮 : TrajectorySpace} (hLAE : AssumptionLAE 𝒮)
    {f : ℕ → (ℕ → ℝ) → ℝ} (hf : IsSupermartingale 𝒮 (fun j S ↦ (f j S : EReal))) :
    IsNullSet 𝒮 {S ∈ 𝒮 | decompStopTime 𝒮 f S < ⊤} := by
  rw [assumptionLAE_def] at hLAE
  rw [isSupermartingale_def] at hf
  let M_sup : Set (ℕ → ℝ) :=
    ⋃ j, {S ∈ 𝒮 | ¬ overlineSigma 𝒮 j (fun T ↦ (f (j + 1) T : EReal)) S ≤ (f j S : EReal)}
  have hnull_sup : IsNullSet 𝒮 M_sup := isNullSet_iUnion hf.2
  have hnull_all : IsNullSet 𝒮 (typeIArbSet 𝒮 ∪ badLSet 𝒮 ∪ M_sup) :=
    isNullSet_union (isNullSet_union (isNullSet_typeIArbSet 𝒮) hLAE.2) hnull_sup
  refine isNullSet_subset ?_ hnull_all
  rintro S ⟨⟨hS, hlt_top⟩, _⟩
  rw [decompStopTime_def, sInf_lt_iff] at hlt_top
  rcases hlt_top with ⟨_, ⟨m, rfl, hbad_m⟩, _⟩
  rw [decompBadAt_def] at hbad_m
  rcases hbad_m with hnL | hgt | ⟨p, rfl, hI, hd⟩
  · refine Or.inl (Or.inr ?_)
    rw [badLSet_def]
    exact ⟨hS, m, hnL⟩
  · exact Or.inr (mem_iUnion.mpr ⟨m, hS, not_le_of_gt hgt⟩)
  · refine Or.inl (Or.inl ?_)
    rw [typeIArbSet_def]
    exact ⟨hS, p, hI, hd⟩

/-- Constructive hedging portfolio `H_j(S)` in the supermartingale decomposition of `f` with error
schedule `δ`, defined canonically on each conditional node space `condSpace 𝒮 S j`. -/
noncomputable def decompPortfolio (𝒮 : TrajectorySpace) (f : ℕ → (ℕ → ℝ) → ℝ) (δ : ℕ → ℝ)
    (j : ℕ) (S : ℕ → ℝ) : ℝ :=
  (fun C : Set (ℕ → ℝ) ↦ by
    classical
    exact if hC : C.Nonempty then
      let S_rep : ℕ → ℝ := Classical.choose hC
      if hgood : (j : ℕ∞) < decompStopTime 𝒮 f S_rep ∧ IsUpDownNode 𝒮 S_rep j ∧
          (∃ p : ℝ × (ℕ → (ℕ → ℝ) → ℝ) × ℕ × (ℕ → ℝ) × (ℕ → ℕ → (ℕ → ℝ) → ℝ),
            IsCondPortfolio 𝒮 S_rep j p.2.1 ∧
            (∀ m, IsNonnegCondPortfolio 𝒮 S_rep j (p.2.2.2.1 m) (p.2.2.2.2 m)) ∧
            (∀ T ∈ C,
              (f (j + 1) T : EReal) ≤ upperAdd (portfolioVal p.1 p.2.1 j p.2.2.1 T : EReal)
                (nonnegSeries (fun m ↦ liminfPortfolio (p.2.2.2.1 m) (p.2.2.2.2 m) j T))) ∧
            upperAdd (p.1 : EReal) (nonnegSeries (fun m ↦ (p.2.2.2.1 m : EReal))) ≤
              ((f j S_rep + δ j : ℝ) : EReal)) then
        let p := Classical.choose hgood.2.2
        (if j < p.2.2.1 then p.2.1 j S_rep else 0) + ∑' m, p.2.2.2.2 m j S_rep
      else 0
    else 0) (condSpace 𝒮 S j)

lemma decompPortfolio_congr_condSpace {𝒮 : TrajectorySpace} {f : ℕ → (ℕ → ℝ) → ℝ}
    {δ : ℕ → ℝ} {j : ℕ} {S T : ℕ → ℝ} (hEq : condSpace 𝒮 T j = condSpace 𝒮 S j) :
    decompPortfolio 𝒮 f δ j T = decompPortfolio 𝒮 f δ j S := by
  dsimp only [decompPortfolio]
  rw [hEq]

/-- The constructive decomposition portfolio `decompPortfolio 𝒮 f δ` is non-anticipative on `𝒮`. -/
theorem isNonAnticipativeSeq_decompPortfolio (𝒮 : TrajectorySpace) (f : ℕ → (ℕ → ℝ) → ℝ)
    (δ : ℕ → ℝ) :
    IsNonAnticipativeSeq 𝒮 (decompPortfolio 𝒮 f δ) :=
  fun _ _ _ _ hT ↦ decompPortfolio_congr_condSpace (condSpace_eq_of_mem hT)

/-- When `decompStopTime 𝒮 f S ≤ j`, the constructive portfolio coordinate `decompPortfolio`
vanishes at `(S, j)`. -/
theorem decompPortfolio_eq_zero_of_stop_le {𝒮 : TrajectorySpace} {f : ℕ → (ℕ → ℝ) → ℝ}
    (hf : IsNonAnticipativeSeq 𝒮 f) (δ : ℕ → ℝ) {j : ℕ} {S : ℕ → ℝ} (hS : S ∈ 𝒮)
    (hle : decompStopTime 𝒮 f S ≤ (j : ℕ∞)) :
    decompPortfolio 𝒮 f δ j S = 0 := by
  classical
  have hC : (condSpace 𝒮 S j).Nonempty := condSpace_nonempty hS j
  dsimp only [decompPortfolio]
  rw [dite_eq_left hC]
  let S_rep := Classical.choose hC
  have hS_rep : S_rep ∈ condSpace 𝒮 S j := Classical.choose_spec hC
  have hiff := (isStoppingTime_decompStopTime hf).lt_iff_lt_of_eq_upto hS_rep.1 hS hS_rep.2 (i := j)
  exact dite_eq_right fun hg ↦ not_lt_of_ge hle (hiff.mp hg.1)

/-- At any node `(S, j)` (`S ∈ 𝒮`) that is not an up-down node, `decompPortfolio 𝒮 f δ j S = 0`. -/
theorem decompPortfolio_eq_zero_of_not_upDown {𝒮 : TrajectorySpace} (f : ℕ → (ℕ → ℝ) → ℝ)
    (δ : ℕ → ℝ) {j : ℕ} {S : ℕ → ℝ} (hS : S ∈ 𝒮) (hnud : ¬ IsUpDownNode 𝒮 S j) :
    decompPortfolio 𝒮 f δ j S = 0 := by
  classical
  have hC : (condSpace 𝒮 S j).Nonempty := condSpace_nonempty hS j
  dsimp only [decompPortfolio]
  rw [dite_eq_left hC]
  let S_rep := Classical.choose hC
  have hS_rep : S_rep ∈ condSpace 𝒮 S j := Classical.choose_spec hC
  exact dite_eq_right fun hg ↦ hnud ((isUpDownNode_congr hS_rep hS).mp hg.2.1)

private lemma decompCoverTuple_exists_of_lt_stop {𝒮 : TrajectorySpace} {f : ℕ → (ℕ → ℝ) → ℝ}
    {δ : ℕ → ℝ} {j : ℕ} {S_rep : ℕ → ℝ} (hδ : 0 < δ j)
    (hlt : (j : ℕ∞) < decompStopTime 𝒮 f S_rep) :
    ∃ p : ℝ × (ℕ → (ℕ → ℝ) → ℝ) × ℕ × (ℕ → ℝ) × (ℕ → ℕ → (ℕ → ℝ) → ℝ),
      IsCondPortfolio 𝒮 S_rep j p.2.1 ∧
      (∀ m, IsNonnegCondPortfolio 𝒮 S_rep j (p.2.2.2.1 m) (p.2.2.2.2 m)) ∧
      (∀ T ∈ condSpace 𝒮 S_rep j,
        (f (j + 1) T : EReal) ≤ upperAdd (portfolioVal p.1 p.2.1 j p.2.2.1 T : EReal)
          (nonnegSeries (fun m ↦ liminfPortfolio (p.2.2.2.1 m) (p.2.2.2.2 m) j T))) ∧
      upperAdd (p.1 : EReal) (nonnegSeries (fun m ↦ (p.2.2.2.1 m : EReal))) ≤
        ((f j S_rep + δ j : ℝ) : EReal) := by
  have hsig_le : overlineSigma 𝒮 j (fun T ↦ (f (j + 1) T : EReal)) S_rep ≤ (f j S_rep : EReal) :=
    overlineSigma_le_of_lt_decompStopTime hlt
  have hsig_lt : overlineSigma 𝒮 j (fun T ↦ (f (j + 1) T : EReal)) S_rep <
      ((f j S_rep + δ j : ℝ) : EReal) :=
    hsig_le.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
  rw [overlineSigma_def, sInf_lt_iff] at hsig_lt
  rcases hsig_lt with ⟨_, ⟨V0, H0, n0, V, H, hcp0, hnp, hcov, rfl⟩, hc⟩
  exact ⟨(V0, H0, n0, V, H), hcp0, hnp, hcov, hc.le⟩

/-- One-step increment bound for `decompPortfolio`: if `j + 1 ≤ decompStopTime 𝒮 f S`,
`PropertyL 𝒮 S (j + 1)` holds, `0 < δ j`, and either `(S, j)` is an up-down node or `delta S j = 0`,
then `f (j + 1) S - f j S ≤ δ j + decompPortfolio 𝒮 f δ j S * delta S j`. -/
theorem decompPortfolio_step_bound {𝒮 : TrajectorySpace} {f : ℕ → (ℕ → ℝ) → ℝ}
    (hf : IsNonAnticipativeSeq 𝒮 f) {δ : ℕ → ℝ} {j : ℕ} {S : ℕ → ℝ} (hS : S ∈ 𝒮)
    (hδ : 0 < δ j) (hstop : ((j + 1 : ℕ) : ℕ∞) ≤ decompStopTime 𝒮 f S)
    (hL_succ : PropertyL 𝒮 S (j + 1)) (hstep : IsUpDownNode 𝒮 S j ∨ delta S j = 0) :
    f (j + 1) S - f j S ≤ δ j + decompPortfolio 𝒮 f δ j S * delta S j := by
  classical
  have hC : (condSpace 𝒮 S j).Nonempty := condSpace_nonempty hS j
  let S_rep := Classical.choose hC
  have hS_rep : S_rep ∈ condSpace 𝒮 S j := Classical.choose_spec hC
  have hlt_S : (j : ℕ∞) < decompStopTime 𝒮 f S :=
    lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self j)) hstop
  have hlt_rep : (j : ℕ∞) < decompStopTime 𝒮 f S_rep :=
    ((isStoppingTime_decompStopTime hf).lt_iff_lt_of_eq_upto hS_rep.1 hS hS_rep.2).mpr hlt_S
  have hex := decompCoverTuple_exists_of_lt_stop hδ hlt_rep
  have hf_j_eq : f j S_rep = f j S := hf j S hS S_rep hS_rep
  have hcond_eq : condSpace 𝒮 S j = condSpace 𝒮 S_rep j := (condSpace_eq_of_mem hS_rep).symm
  rcases hstep with hud | hzero
  · have hud_rep : IsUpDownNode 𝒮 S_rep j := (isUpDownNode_congr hS_rep hS).mpr hud
    have hex' : ∃ p : ℝ × (ℕ → (ℕ → ℝ) → ℝ) × ℕ × (ℕ → ℝ) × (ℕ → ℕ → (ℕ → ℝ) → ℝ),
        IsCondPortfolio 𝒮 S_rep j p.2.1 ∧
        (∀ m, IsNonnegCondPortfolio 𝒮 S_rep j (p.2.2.2.1 m) (p.2.2.2.2 m)) ∧
        (∀ T ∈ condSpace 𝒮 S j,
          (f (j + 1) T : EReal) ≤ upperAdd (portfolioVal p.1 p.2.1 j p.2.2.1 T : EReal)
            (nonnegSeries (fun m ↦ liminfPortfolio (p.2.2.2.1 m) (p.2.2.2.2 m) j T))) ∧
        upperAdd (p.1 : EReal) (nonnegSeries (fun m ↦ (p.2.2.2.1 m : EReal))) ≤
          ((f j S_rep + δ j : ℝ) : EReal) := by
      rwa [hcond_eq]
    have hgood := And.intro hlt_rep (And.intro hud_rep hex')
    let p := Classical.choose hgood.2.2
    have hp_spec := Classical.choose_spec hgood.2.2
    let V0 : ℝ := p.1
    let H0 : ℕ → (ℕ → ℝ) → ℝ := p.2.1
    let n0 : ℕ := p.2.2.1
    let V : ℕ → ℝ := p.2.2.2.1
    let H : ℕ → ℕ → (ℕ → ℝ) → ℝ := p.2.2.2.2
    have hcp0 : IsCondPortfolio 𝒮 S_rep j H0 := hp_spec.1
    have hnp : ∀ m, IsNonnegCondPortfolio 𝒮 S_rep j (V m) (H m) := hp_spec.2.1
    have hcov_S : ∀ T ∈ condSpace 𝒮 S j,
        (f (j + 1) T : EReal) ≤ upperAdd (portfolioVal V0 H0 j n0 T : EReal)
          (nonnegSeries (fun m ↦ liminfPortfolio (V m) (H m) j T)) := hp_spec.2.2.1
    have hcost : upperAdd (V0 : EReal) (nonnegSeries (fun m ↦ (V m : EReal))) ≤
        ((f j S_rep + δ j : ℝ) : EReal) := hp_spec.2.2.2
    have hport_eq : decompPortfolio 𝒮 f δ j S =
        (if j < n0 then H0 j S_rep else 0) + ∑' m, H m j S_rep := by
      dsimp only [decompPortfolio]
      rw [dite_eq_left hC, dite_eq_left hgood]
    have hcp0_S : IsCondPortfolio 𝒮 S j H0 := (IsCondPortfolio.congr_condSpace hS_rep).mp hcp0
    have hnp_S : ∀ m, IsNonnegCondPortfolio 𝒮 S j (V m) (H m) := fun m ↦ by
      rw [isNonnegCondPortfolio_def]
      exact ⟨(IsCondPortfolio.congr_condSpace hS_rep).mp (hnp m).1, (hnp m).2.1,
        fun n hn T hT ↦ (hnp m).2.2 n hn T (hcond_eq ▸ hT)⟩
    have hfm := finite_maturity_superhedging (hf (j + 1)) (Nat.le_succ j) hS hL_succ
      hcp0_S hnp_S hcov_S S (self_mem_condSpace hS (j + 1))
    have hV_nonneg : ∀ m, 0 ≤ V m := fun m ↦ (hnp m).2.1
    have hser_lt : nonnegSeries (fun m ↦ (V m : EReal)) < ⊤ := by
      by_contra hge_top
      have heq_top : nonnegSeries (fun m ↦ (V m : EReal)) = ⊤ := top_unique (le_of_not_gt hge_top)
      rw [heq_top, upperAdd_top] at hcost
      exact not_lt_of_ge hcost (EReal.coe_lt_top _)
    have hV_sum : Summable V := (nonnegSeries_lt_top_iff hV_nonneg).mp hser_lt
    have hcost_real : V0 + ∑' m, V m ≤ f j S + δ j := by
      have hc' : upperAdd (V0 : EReal) (((∑' m, V m : ℝ) : EReal)) ≤
          ((f j S + δ j : ℝ) : EReal) := by
        rw [← nonnegSeries_coe_eq_tsum hV_nonneg hV_sum, ← hf_j_eq]
        exact hcost
      rw [upperAdd_coe, EReal.coe_le_coe_iff] at hc'
      exact hc'
    have hH_sum : Summable (fun m ↦ H m j S_rep) :=
      summable_portfolio_coord hnp hV_sum le_rfl (self_mem_condSpace hS_rep.1 j) hud_rep
        (fun _ h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl j))
    have hv0_step : portfolioVal V0 H0 j (min (j + 1) n0) S =
        V0 + (if j < n0 then H0 j S_rep else 0) * delta S j := by
      by_cases hjn : j < n0
      · have hmin : min (j + 1) n0 = j + 1 := min_eq_left (Nat.succ_le_of_lt hjn)
        have hH0_eq : H0 j S = H0 j S_rep :=
          hcp0 j le_rfl S (hcond_eq ▸ self_mem_condSpace hS j) S_rep
            (self_mem_condSpace hS_rep.1 j) (fun k hk ↦ (hS_rep.2 k hk).symm)
        rw [hmin, portfolioVal_succ V0 H0 (le_rfl : j ≤ j) S, portfolioVal_self, ite_eq_left hjn,
          hH0_eq]
      · have hmin : min (j + 1) n0 = n0 := min_eq_right (Nat.le_succ_of_le (le_of_not_gt hjn))
        rw [hmin, portfolioVal_of_le V0 H0 (le_of_not_gt hjn) S, ite_eq_right hjn, zero_mul,
          add_zero]
    have hvm_step : ∀ m, portfolioVal (V m) (H m) j (j + 1) S =
        V m + H m j S_rep * delta S j := fun m ↦ by
      have hHm_eq : H m j S = H m j S_rep :=
        (hnp m).1 j le_rfl S (hcond_eq ▸ self_mem_condSpace hS j) S_rep
          (self_mem_condSpace hS_rep.1 j) (fun k hk ↦ (hS_rep.2 k hk).symm)
      rw [portfolioVal_succ (V m) (H m) (le_rfl : j ≤ j) S, portfolioVal_self, hHm_eq]
    have hval_nonneg : ∀ m, 0 ≤ portfolioVal (V m) (H m) j (j + 1) S :=
      fun m ↦ (hnp_S m).2.2 (j + 1) (Nat.le_succ j) S (self_mem_condSpace hS j)
    have hval_sum : Summable (fun m ↦ portfolioVal (V m) (H m) j (j + 1) S) := by
      simp_rw [hvm_step]
      exact hV_sum.add (hH_sum.mul_right (delta S j))
    have hval_tsum : (∑' m, portfolioVal (V m) (H m) j (j + 1) S) =
        (∑' m, V m) + (∑' m, H m j S_rep) * delta S j := by
      simp_rw [hvm_step]
      rw [hV_sum.tsum_add (hH_sum.mul_right (delta S j)), tsum_mul_right]
    rw [nonnegSeries_coe_eq_tsum hval_nonneg hval_sum, hv0_step, hval_tsum, upperAdd_coe,
      EReal.coe_le_coe_iff] at hfm
    rw [hport_eq]
    linarith
  · rcases hex with ⟨⟨V0, H0, n0, V, H⟩, hcp0, hnp, hcov, hcost⟩
    have hcp0_S : IsCondPortfolio 𝒮 S j H0 := (IsCondPortfolio.congr_condSpace hS_rep).mp hcp0
    have hnp_S : ∀ m, IsNonnegCondPortfolio 𝒮 S j (V m) (H m) := fun m ↦ by
      rw [isNonnegCondPortfolio_def]
      exact ⟨(IsCondPortfolio.congr_condSpace hS_rep).mp (hnp m).1, (hnp m).2.1,
        fun n hn T hT ↦ (hnp m).2.2 n hn T (hcond_eq ▸ hT)⟩
    have hcov_S : ∀ T ∈ condSpace 𝒮 S j,
        (f (j + 1) T : EReal) ≤ upperAdd (portfolioVal V0 H0 j n0 T : EReal)
          (nonnegSeries (fun m ↦ liminfPortfolio (V m) (H m) j T)) :=
      fun T hT ↦ hcov T (hcond_eq ▸ hT)
    have hfm := finite_maturity_superhedging (hf (j + 1)) (Nat.le_succ j) hS hL_succ
      hcp0_S hnp_S hcov_S S (self_mem_condSpace hS (j + 1))
    have hv0_zero : portfolioVal V0 H0 j (min (j + 1) n0) S = V0 := by
      by_cases hjn : j < n0
      · have hmin : min (j + 1) n0 = j + 1 := min_eq_left (Nat.succ_le_of_lt hjn)
        rw [hmin, portfolioVal_succ V0 H0 (le_rfl : j ≤ j) S, portfolioVal_self, hzero, mul_zero,
          add_zero]
      · have hmin : min (j + 1) n0 = n0 := min_eq_right (Nat.le_succ_of_le (le_of_not_gt hjn))
        rw [hmin, portfolioVal_of_le V0 H0 (le_of_not_gt hjn) S]
    have hvm_zero : (fun m ↦ (portfolioVal (V m) (H m) j (j + 1) S : EReal)) =
        fun m ↦ (V m : EReal) := by
      ext m
      rw [portfolioVal_succ (V m) (H m) (le_rfl : j ≤ j) S, portfolioVal_self, hzero, mul_zero,
        add_zero]
    rw [hv0_zero, hvm_zero] at hfm
    have hle_ereal : (f (j + 1) S : EReal) ≤ ((f j S + δ j : ℝ) : EReal) :=
      hfm.trans (hf_j_eq ▸ hcost)
    have hle_real : f (j + 1) S ≤ f j S + δ j := EReal.coe_le_coe_iff.mp hle_ereal
    rw [hzero, mul_zero, add_zero]
    linarith

/-- Whenever `j + 2 ≤ decompStopTime 𝒮 f S`, both `PropertyL 𝒮 S (j + 1)` and the dichotomy
`IsUpDownNode 𝒮 S j ∨ delta S j = 0` hold automatically, yielding the one-step increment bound. -/
theorem decompPortfolio_step_bound_of_two_le {𝒮 : TrajectorySpace} {f : ℕ → (ℕ → ℝ) → ℝ}
    (hf : IsNonAnticipativeSeq 𝒮 f) {δ : ℕ → ℝ} {j : ℕ} {S : ℕ → ℝ} (hS : S ∈ 𝒮)
    (hδ : 0 < δ j) (hstop : ((j + 2 : ℕ) : ℕ∞) ≤ decompStopTime 𝒮 f S) :
    f (j + 1) S - f j S ≤ δ j + decompPortfolio 𝒮 f δ j S * delta S j := by
  have hlt_j : (j : ℕ∞) < decompStopTime 𝒮 f S :=
    lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (by omega)) hstop
  have hlt_succ : ((j + 1 : ℕ) : ℕ∞) < decompStopTime 𝒮 f S :=
    lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self (j + 1))) hstop
  have hL_j : PropertyL 𝒮 S j := propertyL_of_lt_decompStopTime hlt_j
  have hL_succ : PropertyL 𝒮 S (j + 1) := propertyL_of_lt_decompStopTime hlt_succ
  have hnot_bad_succ : ¬ decompBadAt 𝒮 f S (j + 1) := not_decompBadAt_of_lt_decompStopTime hlt_succ
  have hstep : IsUpDownNode 𝒮 S j ∨ delta S j = 0 := by
    rcases node_four_way_classification hS j with hud | hfl | hI | hII
    · exact Or.inl hud
    · rw [isFlatNode_def] at hfl
      exact Or.inr (hfl.2 S (self_mem_condSpace hS j))
    · by_cases hd : delta S j = 0
      · exact Or.inr hd
      · exfalso
        exact hnot_bad_succ (Or.inr (Or.inr ⟨j, rfl, hI, hd⟩))
    · exact absurd hL_j (not_propertyL_of_typeII hII)
  exact decompPortfolio_step_bound hf hS hδ hlt_succ.le hL_succ hstep

/-- Nondecreasing compensator `A_i(S)` associated with `decompPortfolio 𝒮 f δ`. -/
noncomputable def decompCompensator (𝒮 : TrajectorySpace) (f : ℕ → (ℕ → ℝ) → ℝ) (δ : ℕ → ℝ)
    (i : ℕ) (S : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range i, max 0 (δ j + decompPortfolio 𝒮 f δ j S * delta S j - (f (j + 1) S - f j S))

lemma decompCompensator_def (𝒮 : TrajectorySpace) (f : ℕ → (ℕ → ℝ) → ℝ) (δ : ℕ → ℝ)
    (i : ℕ) (S : ℕ → ℝ) :
    decompCompensator 𝒮 f δ i S =
      ∑ j ∈ Finset.range i,
        max 0 (δ j + decompPortfolio 𝒮 f δ j S * delta S j - (f (j + 1) S - f j S)) := by rfl

@[simp, grind =]
lemma decompCompensator_zero (𝒮 : TrajectorySpace) (f : ℕ → (ℕ → ℝ) → ℝ) (δ : ℕ → ℝ)
    (S : ℕ → ℝ) :
    decompCompensator 𝒮 f δ 0 S = 0 := by
  simp [decompCompensator]

lemma decompCompensator_succ (𝒮 : TrajectorySpace) (f : ℕ → (ℕ → ℝ) → ℝ) (δ : ℕ → ℝ)
    (i : ℕ) (S : ℕ → ℝ) :
    decompCompensator 𝒮 f δ (i + 1) S =
      decompCompensator 𝒮 f δ i S +
        max 0 (δ i + decompPortfolio 𝒮 f δ i S * delta S i - (f (i + 1) S - f i S)) := by
  rw [decompCompensator, decompCompensator, Finset.sum_range_succ]

lemma monotone_decompCompensator (𝒮 : TrajectorySpace) (f : ℕ → (ℕ → ℝ) → ℝ) (δ : ℕ → ℝ)
    (S : ℕ → ℝ) :
    Monotone (fun i ↦ decompCompensator 𝒮 f δ i S) :=
  fun _ _ hij ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij)
    fun _ _ _ ↦ le_max_left 0 _

lemma isNonAnticipativeSeq_decompCompensator {𝒮 : TrajectorySpace} {f : ℕ → (ℕ → ℝ) → ℝ}
    (hf : IsNonAnticipativeSeq 𝒮 f) (δ : ℕ → ℝ) :
    IsNonAnticipativeSeq 𝒮 (decompCompensator 𝒮 f δ) := by
  rw [isNonAnticipativeSeq_def]
  intro i S hS T hT
  rw [decompCompensator_def, decompCompensator_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < i := Finset.mem_range.mp hj
  have hTj : T ∈ condSpace 𝒮 S j := condSpace_mono hj_lt.le hT
  have hTj1 : T ∈ condSpace 𝒮 S (j + 1) := condSpace_mono (Nat.succ_le_of_lt hj_lt) hT
  have hdel : delta T j = delta S j := by
    rw [delta_def, delta_def, hT.2 (j + 1) (Nat.succ_le_of_lt hj_lt), hT.2 j hj_lt.le]
  rw [isNonAnticipativeSeq_decompPortfolio 𝒮 f δ j S hS T hTj, hdel,
    hf (j + 1) S hS T hTj1, hf j S hS T hTj]

lemma decomp_eq_of_decompStopTime_eq_top {𝒮 : TrajectorySpace} {f : ℕ → (ℕ → ℝ) → ℝ}
    (hf : IsNonAnticipativeSeq 𝒮 f) {δ : ℕ → ℝ} (hδ : ∀ j, 0 < δ j) {S : ℕ → ℝ} (hS : S ∈ 𝒮)
    (htop : decompStopTime 𝒮 f S = ⊤) (i : ℕ) :
    f i S = f 0 S + (∑ j ∈ Finset.range i, decompPortfolio 𝒮 f δ j S * delta S j) -
      decompCompensator 𝒮 f δ i S + (∑ j ∈ Finset.range i, δ j) := by
  induction i with
  | zero => simp
  | succ k ih =>
    have hbound := decompPortfolio_step_bound_of_two_le hf hS (hδ k)
      (htop ▸ le_top : ((k + 2 : ℕ) : ℕ∞) ≤ decompStopTime 𝒮 f S)
    have hmax : max 0 (δ k + decompPortfolio 𝒮 f δ k S * delta S k - (f (k + 1) S - f k S)) =
        δ k + decompPortfolio 𝒮 f δ k S * delta S k - (f (k + 1) S - f k S) :=
      max_eq_right (by linarith)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, decompCompensator_succ, hmax]
    linarith

/-- Converse direction of the supermartingale decomposition: if `f` is non-anticipative and admits
uniform `δ`-error decompositions outside a fixed `Ī`-null set `Nf` for every positive sequence `δ`,
then `(f_j)` is a trajectorial supermartingale. -/
theorem isSupermartingale_of_decomposition {𝒮 : TrajectorySpace} {f : ℕ → (ℕ → ℝ) → ℝ}
    (hf : IsNonAnticipativeSeq 𝒮 f)
    (hdecomp : ∃ Nf : Set (ℕ → ℝ), IsNullSet 𝒮 Nf ∧
      ∀ δ : ℕ → ℝ, (∀ j, 0 < δ j) →
        ∃ H A : ℕ → (ℕ → ℝ) → ℝ,
          IsNonAnticipativeSeq 𝒮 H ∧ IsNonAnticipativeSeq 𝒮 A ∧
          (∀ S ∈ 𝒮, Monotone (fun i ↦ A i S)) ∧ (∀ S ∈ 𝒮, A 0 S = 0) ∧
          ∀ S ∈ 𝒮.carrier \ Nf, ∀ i : ℕ,
            f i S = f 0 S + (∑ j ∈ Finset.range i, H j S * delta S j) -
              A i S + (∑ j ∈ Finset.range i, δ j)) :
    IsSupermartingale 𝒮 (fun j S ↦ (f j S : EReal)) := by
  rcases hdecomp with ⟨Nf, hNf, hδ_all⟩
  rw [isSupermartingale_def]
  refine ⟨fun j S hS T hT ↦ congr_arg Real.toEReal (hf j S hS T hT), fun j ↦ ?_⟩
  refine holdsAE_mono (fun S hS hcond_null ↦ ?_) (holdsAE_isCondNullSet_of_isNullSet hNf j)
  have hle_K : ∀ K : ℕ,
      overlineSigma 𝒮 j (fun T ↦ (f (j + 1) T : EReal)) S ≤
        ((f j S + ((K : ℝ) + 1)⁻¹ : ℝ) : EReal) := by
    intro K
    let ε : ℝ := ((K : ℝ) + 1)⁻¹
    have hε : 0 < ε := by positivity
    rcases hδ_all (fun _ ↦ ε) (fun _ ↦ hε) with ⟨H, A, hH, _, hA_mono, _, h_id⟩
    let g : (ℕ → ℝ) → ℝ := portfolioVal (f j S + ε) H j (j + 1)
    have hcond_le : HoldsCondAE 𝒮 S j (fun T ↦ (f (j + 1) T : EReal) ≤ (g T : EReal)) := by
      rw [holdsCondAE_def]
      refine isCondNullSet_subset ?_ hcond_null
      rintro T ⟨⟨hTS, hnle⟩, _⟩
      by_contra hnotMem
      apply hnle
      have hmem : T ∈ 𝒮.carrier \ Nf := ⟨hTS.1, hnotMem⟩
      have hid1 := h_id T hmem (j + 1)
      have hid0 := h_id T hmem j
      rw [Finset.sum_range_succ, Finset.sum_range_succ] at hid1
      have hAj : A j T ≤ A (j + 1) T := hA_mono T hTS.1 (Nat.le_succ j)
      have hf_j : f j T = f j S := hf j S hS T hTS
      have hg_T : g T = f j S + ε + H j T * delta T j := by
        dsimp only [g]
        rw [portfolioVal_succ (f j S + ε) H (le_rfl : j ≤ j) T, portfolioVal_self]
      rw [EReal.coe_le_coe_iff, hg_T, ← hf_j]
      linarith
    exact (overlineSigma_mono_of_condAE_le hcond_le).trans
      (overlineSigma_le_of_portfolioVal (hH.isCondPortfolio S j) fun _ _ ↦ le_rfl)
  induction hsig : overlineSigma 𝒮 j (fun T ↦ (f (j + 1) T : EReal)) S with
  | bot => exact bot_le
  | top =>
    have h0 := hle_K 0
    rw [hsig] at h0
    exact absurd h0 (not_le_of_gt (EReal.coe_lt_top _))
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    by_contra hgt
    have hpos : 0 < r - f j S := sub_pos.mpr (lt_of_not_ge hgt)
    obtain ⟨K, hK⟩ := exists_nat_gt (r - f j S)⁻¹
    have hinv : ((K : ℝ) + 1)⁻¹ < r - f j S :=
      (inv_lt_comm₀ hpos (by positivity)).mp (hK.trans (by linarith))
    have hK_le := hle_K K
    rw [hsig, EReal.coe_le_coe_iff] at hK_le
    linarith

/-- Trajectorial Supermartingale Decomposition Theorem: under `AssumptionLAE 𝒮`, a real-valued
non-anticipative sequence `(f_j)_{j ≥ 0}` is a trajectorial supermartingale if and only if there
exists an `Ī`-null set `Nf` (independent of `δ`) such that for every sequence `δ` of strictly
positive reals, there exist non-anticipative real-valued sequences `H` and `A` with `A`
nondecreasing, `A_0 = 0`, and `f_i(S) = f_0(S) + ∑_{j < i} H_j(S) Δ_j S - A_i(S) + ∑_{j < i} δ_j`
for all `S ∈ 𝒮.carrier \ Nf` and `i ≥ 0`. -/
theorem supermartingale_decomposition_iff {𝒮 : TrajectorySpace} (hLAE : AssumptionLAE 𝒮)
    {f : ℕ → (ℕ → ℝ) → ℝ} (hf : IsNonAnticipativeSeq 𝒮 f) :
    IsSupermartingale 𝒮 (fun j S ↦ (f j S : EReal)) ↔
      ∃ Nf : Set (ℕ → ℝ), IsNullSet 𝒮 Nf ∧
        ∀ δ : ℕ → ℝ, (∀ j, 0 < δ j) →
          ∃ H A : ℕ → (ℕ → ℝ) → ℝ,
            IsNonAnticipativeSeq 𝒮 H ∧ IsNonAnticipativeSeq 𝒮 A ∧
            (∀ S ∈ 𝒮, Monotone (fun i ↦ A i S)) ∧ (∀ S ∈ 𝒮, A 0 S = 0) ∧
            ∀ S ∈ 𝒮.carrier \ Nf, ∀ i : ℕ,
              f i S = f 0 S + (∑ j ∈ Finset.range i, H j S * delta S j) -
                A i S + (∑ j ∈ Finset.range i, δ j) := by
  refine ⟨fun hsup ↦ ?_, isSupermartingale_of_decomposition hf⟩
  refine ⟨{S ∈ 𝒮 | decompStopTime 𝒮 f S < ⊤}, isNullSet_decompStopTime_lt_top hLAE hsup,
    fun δ hδ ↦ ⟨decompPortfolio 𝒮 f δ, decompCompensator 𝒮 f δ,
      isNonAnticipativeSeq_decompPortfolio 𝒮 f δ, isNonAnticipativeSeq_decompCompensator hf δ,
      fun S _ ↦ monotone_decompCompensator 𝒮 f δ S,
      fun S _ ↦ decompCompensator_zero 𝒮 f δ S, ?_⟩⟩
  rintro S ⟨hS, hnot_lt⟩ i
  have htop : decompStopTime 𝒮 f S = ⊤ := top_unique (le_of_not_gt fun hlt ↦ hnot_lt ⟨hS, hlt⟩)
  exact decomp_eq_of_decompStopTime_eq_top hf hδ hS htop i

end PaperLib.ProbabilityTheory.Superhedging
