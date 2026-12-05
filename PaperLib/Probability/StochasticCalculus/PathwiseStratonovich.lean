module

public import PaperLib.Probability.StochasticCalculus.DupireCalculus.HigherOrder
public import PaperLib.Probability.StochasticCalculus.FollmerQuadVar
public import PaperLib.Probability.StochasticCalculus.ItoFormula.Pathwise
public import PaperLib.Probability.StochasticCalculus.Stratonovich
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
public import TauCeti.MeasureTheory.VectorMeasure.FiniteHorizon

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Order.Interval.Set.ProjIcc
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.MeasureTheory.VectorMeasure.RiemannSums

/-!
# Pathwise Stratonovich Integration and the Functional Stratonovich Formula

Deterministic pathwise Stratonovich calculus for non-anticipative functionals on `StoppedPath t ℝ`
along Föllmer quadratic-variation partition sequences (building on `FollmerQuadVar`):
1. **Piecewise-constant step approximations (`stepPathApprox`, `stepStratonovichSum`)**:
   recursive vertical-perturbation approximations, stopping and càdlàg preservation, uniform
   supremum-distance convergence, linearity, and reduction to `stratonovichSum`.
2. **Pathwise Stratonovich integral and step-sum formula**:
   `HasPathwiseStratonovichIntegral`, `pathwiseStratonovichIntegral`, and
   `functional_stratonovich_stepSum` via vertical integration by parts.
3. **Functional Stratonovich Formula, BV identification, and `C²(ℝ)` chain rule**:
   `functional_stratonovich`, `functional_stratonovich_of_hasFollmerQuadVar`, vector-Stieltjes
   identification for continuous BV paths, and the classical `C²(ℝ)` Stratonovich chain rule.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped Topology Interval

namespace ProbabilityTheory

/-! ### 1. Piecewise-Constant Step Approximations and Step-Path Stratonovich Sums -/

section StepPathApproximation

private def clampNode {M : ℕ} (σ : Fin (M + 1) → ℝ) (i : ℕ) : ℝ :=
  σ ⟨min i M, Nat.lt_succ_of_le (min_le_right i M)⟩

private lemma clampNode_of_le {M : ℕ} (σ : Fin (M + 1) → ℝ) {i : ℕ} (hi : i ≤ M) :
    clampNode σ i = σ ⟨i, Nat.lt_succ_of_le hi⟩ := by simp [clampNode, min_eq_left hi]

private lemma clampNode_castSucc {M : ℕ} (σ : Fin (M + 1) → ℝ) (i : Fin M) :
    clampNode σ i.1 = σ i.castSucc := by rw [clampNode_of_le σ i.isLt.le]; rfl

private lemma clampNode_succ {M : ℕ} (σ : Fin (M + 1) → ℝ) (i : Fin M) :
    clampNode σ (i.1 + 1) = σ i.succ := by rw [clampNode_of_le σ i.isLt]; rfl

private lemma clampNode_mono {M : ℕ} {σ : Fin (M + 1) → ℝ} (hσ : Monotone σ) :
    Monotone (clampNode σ) := fun _ _ hij ↦ hσ (min_le_min_right M hij)

/-- Piecewise-constant càdlàg step approximation of `x` along partition `σ : Fin (M + 1) → ℝ`,
built recursively by vertical perturbations `vertPerturb` at consecutive clamped nodes. -/
def stepPathApprox {E : Type*} [AddMonoid E] [Sub E] (x : ℝ → E) {M : ℕ}
    (σ : Fin (M + 1) → ℝ) (n : ℕ) : ℝ → E :=
  Nat.rec (stopPath (σ 0) x) (fun i acc ↦ vertPerturb
    (σ ⟨min (i + 1) M, Nat.lt_succ_of_le (min_le_right (i + 1) M)⟩)
    (x (σ ⟨min (i + 1) M, Nat.lt_succ_of_le (min_le_right (i + 1) M)⟩) -
      x (σ ⟨min i M, Nat.lt_succ_of_le (min_le_right i M)⟩)) acc) n

theorem stepPathApprox_def {E : Type*} [AddMonoid E] [Sub E] (x : ℝ → E) {M : ℕ}
    (σ : Fin (M + 1) → ℝ) (n : ℕ) : stepPathApprox x σ n = Nat.rec (stopPath (σ 0) x)
      (fun i acc ↦ vertPerturb (σ ⟨min (i + 1) M, Nat.lt_succ_of_le (min_le_right (i + 1) M)⟩)
        (x (σ ⟨min (i + 1) M, Nat.lt_succ_of_le (min_le_right (i + 1) M)⟩) -
          x (σ ⟨min i M, Nat.lt_succ_of_le (min_le_right i M)⟩)) acc) n := by rfl

@[simp] theorem stepPathApprox_zero {E : Type*} [AddMonoid E] [Sub E] (x : ℝ → E) {M : ℕ}
    (σ : Fin (M + 1) → ℝ) : stepPathApprox x σ 0 = stopPath (σ 0) x := by rfl

theorem stepPathApprox_succ {E : Type*} [AddMonoid E] [Sub E] (x : ℝ → E) {M : ℕ}
    (σ : Fin (M + 1) → ℝ) (i : ℕ) : stepPathApprox x σ (i + 1) = vertPerturb
      (σ ⟨min (i + 1) M, Nat.lt_succ_of_le (min_le_right (i + 1) M)⟩)
      (x (σ ⟨min (i + 1) M, Nat.lt_succ_of_le (min_le_right (i + 1) M)⟩) -
        x (σ ⟨min i M, Nat.lt_succ_of_le (min_le_right i M)⟩)) (stepPathApprox x σ i) := by rfl

@[simp] theorem stepPathApprox_succ_fin {E : Type*} [AddMonoid E] [Sub E] (x : ℝ → E) {M : ℕ}
    (σ : Fin (M + 1) → ℝ) (i : Fin M) : stepPathApprox x σ (i.1 + 1) =
      vertPerturb (σ i.succ) (x (σ i.succ) - x (σ i.castSucc)) (stepPathApprox x σ i.1) := by
  rw [stepPathApprox_succ]
  change vertPerturb (clampNode σ (i.1 + 1)) (x (clampNode σ (i.1 + 1)) -
    x (clampNode σ i.1)) (stepPathApprox x σ i.1) = _
  rw [clampNode_succ, clampNode_castSucc]

/-- Every `stepPathApprox x σ i` is càdlàg on `[0, T]` whenever `x` is càdlàg on `[0, T]`. -/
theorem stepPathApprox_isCadlagIcc {E : Type*} [TopologicalSpace E] [AddMonoid E]
    [ContinuousAdd E] [Sub E] {T : ℝ} {x : ℝ → E} (hx : IsCadlagIcc T x) {M : ℕ}
    (σ : Fin (M + 1) → ℝ) (i : ℕ) : IsCadlagIcc T (stepPathApprox x σ i) := by
  induction i with
  | zero => exact hx.stopPath (σ 0)
  | succ i ih => rw [stepPathApprox_succ]; exact ih.vertPerturb _ _

/-- Stopping `stepPathApprox x σ i` at any time `r ≥ σ (min i M)` leaves it unchanged. -/
theorem stopPath_stepPathApprox_of_ge {E : Type*} [AddMonoid E] [Sub E] (x : ℝ → E)
    {M : ℕ} {σ : Fin (M + 1) → ℝ} {i : ℕ} {r : ℝ}
    (hr : σ ⟨min i M, Nat.lt_succ_of_le (min_le_right i M)⟩ ≤ r) :
    stopPath r (stepPathApprox x σ i) = stepPathApprox x σ i := by
  cases i with
  | zero => rw [stepPathApprox_zero, stopPath_stopPath, min_eq_right (by simpa using hr)]
  | succ i => rw [stepPathApprox_succ]; exact stopPath_vertPerturb_of_ge hr _ _

theorem stopPath_stepPathApprox_castSucc {E : Type*} [AddMonoid E] [Sub E] (x : ℝ → E)
    {M : ℕ} (σ : Fin (M + 1) → ℝ) (i : Fin M) :
    stopPath (σ i.castSucc) (stepPathApprox x σ i.1) = stepPathApprox x σ i.1 :=
  stopPath_stepPathApprox_of_ge x (clampNode_castSucc σ i).le

theorem stopPath_stepPathApprox_succ {E : Type*} [AddMonoid E] [Sub E] (x : ℝ → E)
    {M : ℕ} {σ : Fin (M + 1) → ℝ} (hσ : Monotone σ) (i : Fin M) :
    stopPath (σ i.succ) (stepPathApprox x σ i.1) = stepPathApprox x σ i.1 :=
  stopPath_stepPathApprox_of_ge x ((clampNode_castSucc σ i).le.trans (hσ (Fin.castSucc_le_succ i)))

/-- For any monotone partition `σ` and `j ≤ i`, stopping `stepPathApprox x σ i` at the `j`-th
clamped node recovers `stepPathApprox x σ j`. -/
theorem stopPath_stepPathApprox {E : Type*} [AddGroup E] {x : ℝ → E} {M : ℕ}
    {σ : Fin (M + 1) → ℝ} (hσ : Monotone σ) {j i : ℕ} (hji : j ≤ i) :
    stopPath (σ ⟨min j M, Nat.lt_succ_of_le (min_le_right j M)⟩)
      (stepPathApprox x σ i) = stepPathApprox x σ j := by
  induction i with
  | zero => obtain rfl : j = 0 := Nat.le_zero.mp hji; exact stopPath_stepPathApprox_of_ge x le_rfl
  | succ i ih =>
      rcases eq_or_lt_of_le hji with rfl | hlt
      · exact stopPath_stepPathApprox_of_ge x le_rfl
      · have hji' := Nat.lt_succ_iff.mp hlt
        change stopPath (clampNode σ j) (vertPerturb (clampNode σ (i + 1))
          (x (clampNode σ (i + 1)) - x (clampNode σ i)) (stepPathApprox x σ i)) = _
        rcases eq_or_lt_of_le (clampNode_mono hσ hji) with heq | hlt_n
        · have hmid : clampNode σ i = clampNode σ (i + 1) := le_antisymm
            (clampNode_mono hσ (Nat.le_succ i)) (heq.symm.trans_le (clampNode_mono hσ hji'))
          rw [hmid, sub_self, vertPerturb_zero, stopPath_stopPath, min_eq_left heq.le]
          exact ih hji'
        · rw [stopPath_vertPerturb_of_le hlt_n.le, ite_eq_right_iff.mpr fun hc ↦ absurd hc hlt_n.ne]
          exact ih hji'

/-- For any monotone partition `σ` and `j ≤ M`, `stepPathApprox x σ j` evaluates at every
`r ≥ σ j` to `x (σ j)`. -/
theorem stepPathApprox_eq_of_ge {E : Type*} [AddCommGroup E] {x : ℝ → E}
    {M : ℕ} {σ : Fin (M + 1) → ℝ} (hσ : Monotone σ) {j : ℕ} (hj : j ≤ M) {r : ℝ}
    (hr : σ ⟨j, Nat.lt_succ_of_le hj⟩ ≤ r) :
    stepPathApprox x σ j r = x (σ ⟨j, Nat.lt_succ_of_le hj⟩) := by
  induction j generalizing r with
  | zero => rw [stepPathApprox_zero]; exact stopPath_eq_of_le (by simpa using hr) x
  | succ j ih =>
      let jf : Fin M := ⟨j, hj⟩
      have hcast : jf.castSucc = ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩ := Fin.ext rfl
      have hsucc : jf.succ = ⟨j + 1, Nat.lt_succ_of_le hj⟩ := Fin.ext rfl
      rw [stepPathApprox_succ_fin (i := jf), vertPerturb_eq_right (hsucc ▸ hr : σ jf.succ ≤ r),
        ih (Nat.le_of_succ_le hj) (hcast ▸ hσ (Fin.castSucc_le_succ jf)), ← hcast, add_sub_cancel,
        hsucc]

private lemma partition_mem_Icc {t : ℝ} {M : ℕ} {σ : Fin (M + 1) → ℝ} (hσ_mono : Monotone σ)
    (hσ_zero : σ 0 = 0) (hσ_last : σ (Fin.last M) = t) (j : Fin (M + 1)) : σ j ∈ Icc 0 t :=
  ⟨hσ_zero ▸ hσ_mono (Fin.zero_le j), hσ_last ▸ hσ_mono (Fin.le_last j)⟩

section StepPathBounds

variable {E : Type*} [NormedAddCommGroup E] {x : ℝ → E} {t δ ε : ℝ} (hε : 0 ≤ ε)
  {M : ℕ} {σ : Fin (M + 1) → ℝ} (hσ_mono : Monotone σ) (hσ_zero : σ 0 = 0)
  (hσ_last : σ (Fin.last M) = t) (hmesh : ∀ i : Fin M, σ i.succ - σ i.castSucc ≤ δ)
  (hosc : ∀ u ∈ Icc 0 t, ∀ v ∈ Icc 0 t, |u - v| ≤ δ → ‖x u - x v‖ ≤ ε)

include hε hσ_mono hσ_zero hσ_last hmesh hosc

private lemma stepPathApprox_norm_sub_le_of_le :
    ∀ (j : ℕ) (hj : j ≤ M), ∀ r ∈ Icc 0 t, r ≤ σ ⟨j, Nat.lt_succ_of_le hj⟩ →
      ‖stepPathApprox x σ j r - x r‖ ≤ ε := by
  intro j hj; induction j with
  | zero =>
      intro r hr hr0
      have hreq : r = 0 := le_antisymm (by simpa [hσ_zero] using hr0) hr.1
      simpa [hreq, hσ_zero, stopPath_eq_of_ge le_rfl] using hε
  | succ j ih =>
      let jf : Fin M := ⟨j, hj⟩
      have hsucc : jf.succ = ⟨j + 1, Nat.lt_succ_of_le hj⟩ := Fin.ext rfl
      intro r hr hr1; rcases eq_or_lt_of_le hr1 with rfl | hrlt
      · simpa [stepPathApprox_eq_of_ge hσ_mono hj le_rfl] using hε
      · rw [stepPathApprox_succ_fin (i := jf), vertPerturb_eq_left (hsucc ▸ hrlt : r < σ jf.succ)]
        rcases le_or_gt r (σ jf.castSucc) with hrj | hjr
        · exact ih (Nat.le_of_succ_le hj) r hr hrj
        · rw [stepPathApprox_eq_of_ge hσ_mono (Nat.le_of_succ_le hj) hjr.le]
          refine hosc _ (partition_mem_Icc hσ_mono hσ_zero hσ_last _) r hr ?_
          rw [abs_sub_comm]; change |r - σ jf.castSucc| ≤ δ
          rw [abs_of_nonneg (sub_nonneg.mpr hjr.le)]
          exact (sub_le_sub_right (le_of_lt hrlt) _).trans (hmesh jf)

private lemma stepPathApprox_norm_sub_le_of_lt_succ {i : Fin M} {r u : ℝ} (hr : r ∈ Icc 0 t)
    (hu : u ∈ Icc (σ i.castSucc) (σ i.succ)) (hru : r ≤ u) :
    ‖stepPathApprox x σ i.1 r - x r‖ ≤ ε := by
  rcases le_or_gt r (σ i.castSucc) with hri | hir
  · exact stepPathApprox_norm_sub_le_of_le
      hε hσ_mono hσ_zero hσ_last hmesh hosc i.1 i.isLt.le r hr hri
  · rw [stepPathApprox_eq_of_ge hσ_mono i.isLt.le hir.le]
    refine hosc _ (partition_mem_Icc hσ_mono hσ_zero hσ_last _) r hr ?_
    rw [abs_sub_comm]; change |r - σ i.castSucc| ≤ δ
    rw [abs_of_nonneg (sub_nonneg.mpr hir.le)]
    exact (sub_le_sub_right (hru.trans hu.2) _).trans (hmesh i)

/-- Uniform distance bound between `x` and its terminal step approximation `stepPathApprox x σ M`
on `[0, t]`. -/
theorem supDistIcc_stepPathApprox_le (ht : 0 ≤ t) (hx : ContinuousOn x (Icc 0 t)) :
    supDistIcc t x (stepPathApprox x σ M) ≤ ε :=
  (supDistIcc_le_iff ht (ContinuousOn.isCadlagIcc hx)
    (stepPathApprox_isCadlagIcc (ContinuousOn.isCadlagIcc hx) σ M)).mpr fun r hr ↦ by
      rw [norm_sub_rev]; exact stepPathApprox_norm_sub_le_of_le
        hε hσ_mono hσ_zero hσ_last hmesh hosc M le_rfl r hr (hσ_last ▸ hr.2)

/-- Uniform distance bound on `[0, t]` between `stopPath u x` and
`stopPath u (stepPathApprox x σ i.1)` for any `u ∈ [σ i.castSucc, σ i.succ]`. -/
theorem supDistIcc_stopPath_stepPathApprox_le (ht : 0 ≤ t) (hx : ContinuousOn x (Icc 0 t))
    {i : Fin M} {u : ℝ} (hu : u ∈ Icc (σ i.castSucc) (σ i.succ)) :
    supDistIcc t (stopPath u x) (stopPath u (stepPathApprox x σ i.1)) ≤ ε :=
  (supDistIcc_le_iff ht ((ContinuousOn.isCadlagIcc hx).stopPath u)
    ((stepPathApprox_isCadlagIcc (ContinuousOn.isCadlagIcc hx) σ i.1).stopPath u)).mpr
    fun r hr ↦ by
      rcases le_or_gt r u with hru | hur
      · rw [stopPath_eq_of_ge hru, stopPath_eq_of_ge hru, norm_sub_rev]
        exact stepPathApprox_norm_sub_le_of_lt_succ hε hσ_mono hσ_zero hσ_last hmesh hosc hr hu hru
      · have hu_m : u ∈ Icc 0 t := ⟨(partition_mem_Icc hσ_mono hσ_zero hσ_last _).1.trans hu.1,
          hu.2.trans (partition_mem_Icc hσ_mono hσ_zero hσ_last _).2⟩
        rw [stopPath_eq_of_le hur.le, stopPath_eq_of_le hur.le, norm_sub_rev]
        exact stepPathApprox_norm_sub_le_of_lt_succ
          hε hσ_mono hσ_zero hσ_last hmesh hosc hu_m hu le_rfl

/-- Stopped-path distance bound between `(σ i.succ, x)` and the vertical interpolation
`(σ i.succ, vertPerturb (σ i.succ) (θ • Δ_i) (stepPathApprox x σ i.1))` for `θ ∈ [0, 1]`. -/
theorem stoppedPathDist_vertPerturb_stepPathApprox_le [NormedSpace ℝ E] (ht : 0 ≤ t)
    (hx : ContinuousOn x (Icc 0 t)) (i : Fin M) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    stoppedPathDist t (σ i.succ) x (σ i.succ) (vertPerturb (σ i.succ)
      (θ • (x (σ i.succ) - x (σ i.castSucc))) (stepPathApprox x σ i.1)) ≤ ε := by
  rw [stoppedPathDist_same_time]
  refine (supDistIcc_le_iff ht ((ContinuousOn.isCadlagIcc hx).stopPath _)
    (((stepPathApprox_isCadlagIcc (ContinuousOn.isCadlagIcc hx) σ i.1).vertPerturb _ _).stopPath
      _)).mpr fun r hr ↦ ?_
  rw [stopPath_vertPerturb_of_ge le_rfl]
  rcases lt_or_ge r (σ i.succ) with hrlt | hrge
  · rw [stopPath_eq_of_ge hrlt.le, vertPerturb_eq_left hrlt, norm_sub_rev]
    exact stepPathApprox_norm_sub_le_of_lt_succ hε hσ_mono hσ_zero hσ_last hmesh hosc hr
      ⟨hσ_mono (Fin.castSucc_le_succ i), le_rfl⟩ hrlt.le
  · rw [stopPath_eq_of_le hrge, vertPerturb_eq_right hrge,
      stepPathApprox_eq_of_ge hσ_mono i.isLt.le (hσ_mono (Fin.castSucc_le_succ i))]
    have hrew : x (σ i.succ) - (x (σ i.castSucc) + θ • (x (σ i.succ) - x (σ i.castSucc))) =
        (1 - θ) • (x (σ i.succ) - x (σ i.castSucc)) := by rw [sub_smul, one_smul]; abel
    change ‖x (σ i.succ) - (x (σ i.castSucc) + θ • (x (σ i.succ) - x (σ i.castSucc)))‖ ≤ ε
    rw [hrew, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ.2)]
    have hosc_i := hosc _ (partition_mem_Icc hσ_mono hσ_zero hσ_last i.succ) _
      (partition_mem_Icc hσ_mono hσ_zero hσ_last i.castSucc)
      (by rw [abs_of_nonneg (sub_nonneg.mpr (hσ_mono (Fin.castSucc_le_succ i)))]; exact hmesh i)
    exact (mul_le_mul (by linarith [hθ.1]) hosc_i (norm_nonneg _) zero_le_one).trans_eq (one_mul ε)

end StepPathBounds

/-- Uniform convergence of terminal step approximations `stepPathApprox x (σ k) (M k)` to `x`
in `supDistIcc t` along any vanishing-mesh partition family `σ`. -/
theorem tendsto_supDistIcc_stepPathApprox_zero {E : Type*} [NormedAddCommGroup E] {x : ℝ → E}
    {t : ℝ} (ht : 0 ≤ t) (hx : ContinuousOn x (Icc 0 t)) {κ : Type*} {l : Filter κ}
    {M : κ → ℕ} {σ : ∀ k, Fin (M k + 1) → ℝ} (hσ_mono : ∀ k, Monotone (σ k))
    (hσ_zero : ∀ k, σ k 0 = 0) (hσ_last : ∀ k, σ k (Fin.last (M k)) = t)
    {δ : κ → ℝ} (hmesh : ∀ k (i : Fin (M k)), σ k i.succ - σ k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ supDistIcc t x (stepPathApprox x (σ k) (M k))) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hx) (ε / 2) (half_pos hε)
  filter_upwards [hδ.eventually (Iio_mem_nhds hη)] with k hk
  have hle := supDistIcc_stepPathApprox_le (half_pos hε).le (hσ_mono k) (hσ_zero k) (hσ_last k)
    (hmesh k) (fun u hu v hv huv ↦ by
      simpa [dist_eq_norm] using huc u hu v hv (by rw [Real.dist_eq]; exact huv.trans hk.le))
    ht hx
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (supDistIcc_nonneg _ _ _)]
  exact hle.trans_lt (half_lt_self hε)

/-- Step-path midpoint Stratonovich sum of a functional integrand `g : ℝ → (ℝ → ℝ) → ℝ` along
`x` and a partition `σ : Fin (M + 1) → ℝ`, evaluating `g` at `(σ i.succ, y_i)` and
`(σ i.succ, y_{i+1})`. -/
def stepStratonovichSum (g : ℝ → (ℝ → ℝ) → ℝ) (x : ℝ → ℝ) {M : ℕ}
    (σ : Fin (M + 1) → ℝ) : ℝ :=
  ∑ i : Fin M, ((g (σ i.succ) (stepPathApprox x σ i.1) +
      g (σ i.succ) (stepPathApprox x σ (i.1 + 1))) / 2) * (x (σ i.succ) - x (σ i.castSucc))

theorem stepStratonovichSum_def (g : ℝ → (ℝ → ℝ) → ℝ) (x : ℝ → ℝ) {M : ℕ}
    (σ : Fin (M + 1) → ℝ) : stepStratonovichSum g x σ = ∑ i : Fin M,
      ((g (σ i.succ) (stepPathApprox x σ i.1) + g (σ i.succ) (stepPathApprox x σ (i.1 + 1))) /
        2) * (x (σ i.succ) - x (σ i.castSucc)) := by rfl

@[simp] theorem stepStratonovichSum_zero (g : ℝ → (ℝ → ℝ) → ℝ) (x : ℝ → ℝ) (σ : Fin 1 → ℝ) :
    stepStratonovichSum g x σ = 0 := by simp [stepStratonovichSum_def]

@[simp] theorem stepStratonovichSum_zero_left (x : ℝ → ℝ) {M : ℕ} (σ : Fin (M + 1) → ℝ) :
    stepStratonovichSum (0 : ℝ → (ℝ → ℝ) → ℝ) x σ = 0 := by simp [stepStratonovichSum_def]

@[simp] theorem stepStratonovichSum_add_left (g₁ g₂ : ℝ → (ℝ → ℝ) → ℝ) (x : ℝ → ℝ) {M : ℕ}
    (σ : Fin (M + 1) → ℝ) : stepStratonovichSum (g₁ + g₂) x σ =
      stepStratonovichSum g₁ x σ + stepStratonovichSum g₂ x σ := by
  simp only [stepStratonovichSum_def, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ by ring

@[simp] theorem stepStratonovichSum_smul_left (c : ℝ) (g : ℝ → (ℝ → ℝ) → ℝ) (x : ℝ → ℝ) {M : ℕ}
    (σ : Fin (M + 1) → ℝ) : stepStratonovichSum (c • g) x σ = c * stepStratonovichSum g x σ := by
  simp only [stepStratonovichSum_def, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

@[simp] theorem stepStratonovichSum_neg_left (g : ℝ → (ℝ → ℝ) → ℝ) (x : ℝ → ℝ) {M : ℕ}
    (σ : Fin (M + 1) → ℝ) : stepStratonovichSum (-g) x σ = -stepStratonovichSum g x σ := by
  simp only [stepStratonovichSum_def, Pi.neg_apply, ← sum_neg_distrib]
  exact sum_congr rfl fun _ _ ↦ by ring

@[simp] theorem stepStratonovichSum_sub_left (g₁ g₂ : ℝ → (ℝ → ℝ) → ℝ) (x : ℝ → ℝ) {M : ℕ}
    (σ : Fin (M + 1) → ℝ) : stepStratonovichSum (g₁ - g₂) x σ =
      stepStratonovichSum g₁ x σ - stepStratonovichSum g₂ x σ := by
  simp only [sub_eq_add_neg, stepStratonovichSum_add_left, stepStratonovichSum_neg_left]

/-- Reduction of `stepStratonovichSum` to the classical midpoint sum `stratonovichSum` for
state-dependent integrands `g s y = h (y s)`. -/
theorem stepStratonovichSum_eq_stratonovichSum_of_state {g : ℝ → (ℝ → ℝ) → ℝ} {h : ℝ → ℝ}
    (hgh : ∀ s y, g s y = h (y s)) (x : ℝ → ℝ) {M : ℕ} {σ : Fin (M + 1) → ℝ}
    (hσ : Monotone σ) : stepStratonovichSum g x σ = stratonovichSum (h ∘ x) x σ := by
  rw [stepStratonovichSum_def, stratonovichSum_eq_midpoint]; refine sum_congr rfl fun i _ ↦ ?_
  have hcast : i.castSucc = ⟨i.1, Nat.lt_succ_of_le i.isLt.le⟩ := Fin.ext rfl
  have hsucc : i.succ = ⟨i.1 + 1, Nat.lt_succ_of_le i.isLt⟩ := Fin.ext rfl
  rw [hgh, hgh, stepPathApprox_eq_of_ge hσ i.isLt.le (hcast ▸ hσ (Fin.castSucc_le_succ i)),
    stepPathApprox_eq_of_ge hσ i.isLt (hsucc ▸ le_rfl), ← hcast, ← hsucc,
    Function.comp_apply, Function.comp_apply]

/-- Congruence of `stepStratonovichSum` for two functionals agreeing on `(0, t]` over càdlàg
paths. -/
theorem stepStratonovichSum_congr_stopped {g₁ g₂ : ℝ → (ℝ → ℝ) → ℝ} {t : ℝ} {x : ℝ → ℝ}
    (hx : IsCadlagIcc t x) {M : ℕ} {σ : Fin (M + 1) → ℝ} (hσ_mono : Monotone σ)
    (hσ_mem : ∀ j, σ j ∈ Icc 0 t)
    (hg : ∀ r ∈ Ioc 0 t, ∀ y, IsCadlagIcc t y → g₁ r y = g₂ r y) :
    stepStratonovichSum g₁ x σ = stepStratonovichSum g₂ x σ := by
  rw [stepStratonovichSum_def, stepStratonovichSum_def]; refine sum_congr rfl fun i _ ↦ ?_
  rcases eq_or_lt_of_le (hσ_mono (Fin.castSucc_le_succ i)) with heq | hlt
  · simp [heq]
  · have hr_m : σ i.succ ∈ Ioc 0 t := ⟨(hσ_mem i.castSucc).1.trans_lt hlt, (hσ_mem i.succ).2⟩
    rw [hg _ hr_m _ (stepPathApprox_isCadlagIcc hx σ i.1),
      hg _ hr_m _ (stepPathApprox_isCadlagIcc hx σ (i.1 + 1))]

end StepPathApproximation

/-! ### 2. Pathwise Stratonovich Integral and Step-Sum Formula -/

section PathwiseStratonovichIntegral

/-- Pathwise Stratonovich integral predicate along a partition family `τ` stopped at horizon `t`,
defined via convergence of `stepStratonovichSum g x (stoppedPartition t (τ k))` to `I`. -/
def HasPathwiseStratonovichIntegral (g : ℝ → (ℝ → ℝ) → ℝ) (x : ℝ → ℝ) (t : ℝ)
    {κ : Type*} (l : Filter κ) {M : κ → ℕ} (τ : ∀ k, Fin (M k + 1) → ℝ) (I : ℝ) : Prop :=
  Tendsto (fun k ↦ stepStratonovichSum g x (stoppedPartition t (τ k))) l (𝓝 I)

theorem hasPathwiseStratonovichIntegral_iff (g : ℝ → (ℝ → ℝ) → ℝ) (x : ℝ → ℝ) (t : ℝ)
    {κ : Type*} (l : Filter κ) {M : κ → ℕ} (τ : ∀ k, Fin (M k + 1) → ℝ) (I : ℝ) :
    HasPathwiseStratonovichIntegral g x t l τ I ↔
      Tendsto (fun k ↦ stepStratonovichSum g x (stoppedPartition t (τ k))) l (𝓝 I) := by rfl

/-- Value of the pathwise Stratonovich integral of `g` against `x` on `[0, t]` along `τ`. -/
def pathwiseStratonovichIntegral (g : ℝ → (ℝ → ℝ) → ℝ) (x : ℝ → ℝ) (t : ℝ)
    {κ : Type*} (l : Filter κ) {M : κ → ℕ} (τ : ∀ k, Fin (M k + 1) → ℝ) : ℝ :=
  limUnder l (fun k ↦ stepStratonovichSum g x (stoppedPartition t (τ k)))

theorem pathwiseStratonovichIntegral_def (g : ℝ → (ℝ → ℝ) → ℝ) (x : ℝ → ℝ) (t : ℝ)
    {κ : Type*} (l : Filter κ) {M : κ → ℕ} (τ : ∀ k, Fin (M k + 1) → ℝ) :
    pathwiseStratonovichIntegral g x t l τ =
      limUnder l (fun k ↦ stepStratonovichSum g x (stoppedPartition t (τ k))) := by rfl

section IntegralAPI
variable {g g₁ g₂ : ℝ → (ℝ → ℝ) → ℝ} {x : ℝ → ℝ} {t : ℝ} {κ : Type*} {l : Filter κ}
  {M : κ → ℕ} {τ : ∀ k, Fin (M k + 1) → ℝ} {I I₁ I₂ : ℝ}

theorem HasPathwiseStratonovichIntegral.eq [l.NeBot]
    (h : HasPathwiseStratonovichIntegral g x t l τ I) :
    pathwiseStratonovichIntegral g x t l τ = I := h.limUnder_eq

theorem HasPathwiseStratonovichIntegral.unique [l.NeBot]
    (h₁ : HasPathwiseStratonovichIntegral g x t l τ I₁)
    (h₂ : HasPathwiseStratonovichIntegral g x t l τ I₂) : I₁ = I₂ := tendsto_nhds_unique h₁ h₂

theorem hasPathwiseStratonovichIntegral_zero (x : ℝ → ℝ) (t : ℝ) {κ : Type*} (l : Filter κ)
    {M : κ → ℕ} (τ : ∀ k, Fin (M k + 1) → ℝ) :
    HasPathwiseStratonovichIntegral (0 : ℝ → (ℝ → ℝ) → ℝ) x t l τ 0 := by
  simpa only [hasPathwiseStratonovichIntegral_iff, stepStratonovichSum_zero_left] using
    tendsto_const_nhds

theorem hasPathwiseStratonovichIntegral_const_zero (x : ℝ → ℝ) (t : ℝ) {κ : Type*}
    (l : Filter κ) {M : κ → ℕ} (τ : ∀ k, Fin (M k + 1) → ℝ) :
    HasPathwiseStratonovichIntegral (fun _ _ ↦ 0) x t l τ 0 :=
  hasPathwiseStratonovichIntegral_zero x t l τ

theorem hasPathwiseStratonovichIntegral_zero_time (g : ℝ → (ℝ → ℝ) → ℝ) (x : ℝ → ℝ)
    {κ : Type*} (l : Filter κ) {M : κ → ℕ} {τ : ∀ k, Fin (M k + 1) → ℝ}
    (hτ_mono : ∀ k, Monotone (τ k)) (hτ_zero : ∀ k, 0 ≤ τ k 0) :
    HasPathwiseStratonovichIntegral g x 0 l τ 0 := by
  have hz (k : κ) : stepStratonovichSum g x (stoppedPartition 0 (τ k)) = 0 := by
    rw [stepStratonovichSum_def]; refine sum_eq_zero fun i _ ↦ ?_
    have h0 (j : Fin (M k + 1)) := min_eq_right ((hτ_zero k).trans (hτ_mono k (Fin.zero_le j)))
    simp only [stoppedPartition_apply, h0, sub_self, mul_zero]
  simpa only [hasPathwiseStratonovichIntegral_iff, hz] using tendsto_const_nhds

theorem hasPathwiseStratonovichIntegral_const (c : ℝ) (x : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t)
    {κ : Type*} (l : Filter κ) {M : κ → ℕ} {τ : ∀ k, Fin (M k + 1) → ℝ}
    (hτ_zero : ∀ k, τ k 0 = 0) (hτ_last : ∀ k, t ≤ τ k (Fin.last (M k))) :
    HasPathwiseStratonovichIntegral (fun _ _ ↦ c) x t l τ (c * (x t - x 0)) := by
  have heq (k : κ) : stepStratonovichSum (fun _ _ ↦ c) x (stoppedPartition t (τ k)) =
      c * (x t - x 0) := by
    rw [stepStratonovichSum_def]
    simp_rw [show ∀ a : ℝ, (c + c) / 2 * a = c * a from fun _ ↦ by ring, ← mul_sum,
      Fin.sum_univ_succ_sub_castSucc fun j ↦ x (stoppedPartition t (τ k) j),
      stoppedPartition_last (hτ_last k), stoppedPartition_zero (hτ_zero k ▸ ht), hτ_zero k]
  simpa only [hasPathwiseStratonovichIntegral_iff, heq] using tendsto_const_nhds

theorem HasPathwiseStratonovichIntegral.add
    (h₁ : HasPathwiseStratonovichIntegral g₁ x t l τ I₁)
    (h₂ : HasPathwiseStratonovichIntegral g₂ x t l τ I₂) :
    HasPathwiseStratonovichIntegral (g₁ + g₂) x t l τ (I₁ + I₂) := by
  simpa only [hasPathwiseStratonovichIntegral_iff, stepStratonovichSum_add_left] using
    Filter.Tendsto.add h₁ h₂

theorem HasPathwiseStratonovichIntegral.smul (c : ℝ)
    (h : HasPathwiseStratonovichIntegral g x t l τ I) :
    HasPathwiseStratonovichIntegral (c • g) x t l τ (c * I) := by
  simpa only [hasPathwiseStratonovichIntegral_iff, stepStratonovichSum_smul_left] using
    h.const_mul c

theorem HasPathwiseStratonovichIntegral.neg
    (h : HasPathwiseStratonovichIntegral g x t l τ I) :
    HasPathwiseStratonovichIntegral (-g) x t l τ (-I) := by
  simpa only [hasPathwiseStratonovichIntegral_iff, stepStratonovichSum_neg_left] using
    Filter.Tendsto.neg h

theorem HasPathwiseStratonovichIntegral.sub
    (h₁ : HasPathwiseStratonovichIntegral g₁ x t l τ I₁)
    (h₂ : HasPathwiseStratonovichIntegral g₂ x t l τ I₂) :
    HasPathwiseStratonovichIntegral (g₁ - g₂) x t l τ (I₁ - I₂) := by
  simpa only [hasPathwiseStratonovichIntegral_iff, stepStratonovichSum_sub_left] using
    Filter.Tendsto.sub h₁ h₂

theorem HasPathwiseStratonovichIntegral.congr_stopped (ht : 0 ≤ t) (hx : IsCadlagIcc t x)
    (hτ_mono : ∀ k, Monotone (τ k)) (hτ_zero : ∀ k, 0 ≤ τ k 0)
    (hg : ∀ r ∈ Ioc 0 t, ∀ y, IsCadlagIcc t y → g₁ r y = g₂ r y)
    (h : HasPathwiseStratonovichIntegral g₁ x t l τ I) :
    HasPathwiseStratonovichIntegral g₂ x t l τ I :=
  h.congr fun k ↦ stepStratonovichSum_congr_stopped hx (Monotone.stoppedPartition (hτ_mono k))
    (fun j ↦ by
      rw [stoppedPartition_apply]
      exact ⟨le_min ((hτ_zero k).trans (hτ_mono k (Fin.zero_le j))) ht, min_le_right _ _⟩) hg

theorem pathwiseStratonovichIntegral_congr_stopped (ht : 0 ≤ t) (hx : IsCadlagIcc t x)
    (hτ_mono : ∀ k, Monotone (τ k)) (hτ_zero : ∀ k, 0 ≤ τ k 0)
    (hg : ∀ r ∈ Ioc 0 t, ∀ y, IsCadlagIcc t y → g₁ r y = g₂ r y) :
    pathwiseStratonovichIntegral g₁ x t l τ = pathwiseStratonovichIntegral g₂ x t l τ := by
  simp only [pathwiseStratonovichIntegral_def]; congr 1; ext k
  exact stepStratonovichSum_congr_stopped hx (Monotone.stoppedPartition (hτ_mono k))
    (fun j ↦ by
      rw [stoppedPartition_apply]
      exact ⟨le_min ((hτ_zero k).trans (hτ_mono k (Fin.zero_le j))) ht, min_le_right _ _⟩) hg
end IntegralAPI

private lemma abs_min_sub_min_le_abs (v a b : ℝ) : |min v a - min v b| ≤ |a - b| := by
  simp only [min_def]; split_ifs <;> simp only [abs_le] <;>
    constructor <;> linarith [le_abs_self (a - b), neg_abs_le (a - b)]

private lemma stoppedPathDist_self_lt_of_dist {x : ℝ → ℝ} {t δ : ℝ} (ht : 0 ≤ t)
    (hx : ContinuousOn x (Icc 0 t)) (hδ : 0 < δ) :
    ∃ r > 0, ∀ s ∈ Icc 0 t, ∀ u ∈ Icc 0 t, |s - u| < r → stoppedPathDist t s x u x < δ := by
  obtain ⟨r₁, hr₁, huc⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hx) (δ / 4) (by positivity)
  refine ⟨min r₁ (δ / 2), lt_min hr₁ (by positivity), fun s hs u hu hsu ↦ ?_⟩
  have hsup : supDistIcc t (stopPath s x) (stopPath u x) ≤ δ / 4 :=
    (supDistIcc_le_iff ht ((ContinuousOn.isCadlagIcc hx).stopPath s)
      ((ContinuousOn.isCadlagIcc hx).stopPath u)).mpr fun v hv ↦ by
      rw [stopPath_apply, stopPath_apply, Real.norm_eq_abs, ← Real.dist_eq]
      exact huc _ ⟨le_min hv.1 hs.1, (min_le_left _ _).trans hv.2⟩ _
        ⟨le_min hv.1 hu.1, (min_le_left _ _).trans hv.2⟩ (by
          rw [Real.dist_eq]
          exact (abs_min_sub_min_le_abs v s u).trans (lt_of_lt_of_le hsu (min_le_left _ _)).le)
  rw [stoppedPathDist_def]; linarith [lt_of_lt_of_le hsu (min_le_right r₁ (δ / 2))]

private lemma stoppedContinuous_tube {x : ℝ → ℝ} {t ε : ℝ} (ht : 0 ≤ t)
    (hx : ContinuousOn x (Icc 0 t)) {G : ℝ → (ℝ → ℝ) → ℝ} (hG : IsStoppedContinuous t G)
    (hε : 0 < ε) :
    ∃ η > 0, ∀ s ∈ Icc 0 t, ∀ s' ∈ Icc 0 t, ∀ y, IsCadlagIcc t y →
      stoppedPathDist t s x s' y < η → |G s x - G s' y| < ε := by
  have hx_cad := ContinuousOn.isCadlagIcc hx
  have hbase (s : Icc (0 : ℝ) t) : ∃ d > 0, ∀ s' ∈ Icc 0 t, ∀ y, IsCadlagIcc t y →
      stoppedPathDist t s.1 x s' y < d → |G s.1 x - G s' y| < ε / 2 := by
    obtain ⟨d, hd, h⟩ := ((isStoppedContinuous_iff t G).mp hG).2 s.1 s.2 x hx_cad (ε / 2)
      (half_pos hε)
    exact ⟨d, hd, fun s' hs' y hy hd' ↦ by simpa [Real.dist_eq] using h s' hs' y hy hd'⟩
  choose δ hδ hloc using hbase
  have hball0 (s : Icc (0 : ℝ) t) : ∃ r > 0, ∀ v ∈ Icc 0 t,
      |s.1 - v| < r → stoppedPathDist t s.1 x v x < δ s / 2 := by
    obtain ⟨u, hu, hd⟩ := stoppedPathDist_self_lt_of_dist ht hx (half_pos (hδ s))
    exact ⟨u, hu, fun v hv hsv ↦ hd s.1 s.2 v hv hsv⟩
  choose r hr hball using hball0
  obtain ⟨S, hS⟩ := isCompact_Icc.elim_finite_subcover
    (fun s : Icc (0 : ℝ) t ↦ Metric.ball s.1 (r s)) (fun _ ↦ Metric.isOpen_ball)
    (fun u hu ↦ mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (hr _)⟩)
  have hS_ne : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 := hS (left_mem_Icc.mpr ht); simp [hemp] at h0
  refine ⟨S.inf' hS_ne (fun s ↦ δ s / 2), (lt_inf'_iff hS_ne).mpr fun s _ ↦ half_pos (hδ s),
    fun s hs s' hs' y hy hd ↦ ?_⟩
  obtain ⟨s₀, hs₀S, hs_ball⟩ := mem_iUnion₂.mp (hS hs)
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hs_ball
  have h1 := hloc s₀ s hs x hx_cad ((hball s₀ s hs hs_ball).trans (half_lt_self (hδ s₀)))
  have htri : stoppedPathDist t s₀.1 x s' y < δ s₀ :=
    (stoppedPathDist_triangle ht hx_cad hx_cad hy
      (t₁ := s₀.1) (t₂ := s) (t₃ := s') (x₁ := x) (x₂ := x) (x₃ := y)).trans_lt
      (by linarith [hball s₀ s hs hs_ball, inf'_le (fun s ↦ δ s / 2) hs₀S])
  linarith [abs_sub_le (G s x) (G s₀.1 x) (G s' y), abs_sub_comm (G s x) (G s₀.1 x),
    hloc s₀ s' hs' y hy htri]

private lemma continuousOn_eval_stopped {x : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hx : ContinuousOn x (Icc 0 t)) {G : ℝ → (ℝ → ℝ) → ℝ} (hG : IsStoppedContinuous t G) :
    ContinuousOn (fun s ↦ G s (stopPath s x)) (Icc 0 t) := by
  rw [Metric.continuousOn_iff]; intro s hs ε hε
  obtain ⟨δ, hδ, hloc⟩ := ((isStoppedContinuous_iff t G).mp hG).2 s hs x
    (ContinuousOn.isCadlagIcc hx) ε hε
  obtain ⟨r, hr, hdist⟩ := stoppedPathDist_self_lt_of_dist ht hx hδ
  refine ⟨r, hr, fun u hu hsu ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_comm] at hsu
  rw [← hG.isNonAnticipative.eq_stopPath hs (ContinuousOn.isCadlagIcc hx),
    ← hG.isNonAnticipative.eq_stopPath hu (ContinuousOn.isCadlagIcc hx), Real.dist_eq,
    abs_sub_comm]
  simpa [Real.norm_eq_abs] using hloc u hu x (ContinuousOn.isCadlagIcc hx) (hdist s hs u hu hsu)

private lemma continuousOn_stepPath_eval {t a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ t)
    {G : ℝ → (ℝ → ℝ) → ℝ} (hG : IsStoppedContinuous t G) {y : ℝ → ℝ}
    (hy : IsCadlagIcc t y) (hy_stop : stopPath a y = y) :
    ContinuousOn (fun u ↦ G u y) (Icc a b) := by
  rw [Metric.continuousOn_iff]; intro u hu ε hε
  obtain ⟨δ, hδ, hloc⟩ := ((isStoppedContinuous_iff t G).mp hG).2 u ⟨ha.trans hu.1, hu.2.trans hb⟩
    y hy ε hε
  refine ⟨δ, hδ, fun v hv hvu ↦ ?_⟩
  have hsu : stopPath u y = y := by rw [← hy_stop, stopPath_stopPath, min_eq_right hu.1, hy_stop]
  have hsv : stopPath v y = y := by rw [← hy_stop, stopPath_stopPath, min_eq_right hv.1, hy_stop]
  rw [Real.dist_eq, abs_sub_comm]
  simpa [Real.norm_eq_abs] using hloc v ⟨ha.trans hv.1, hv.2.trans hb⟩ y hy (by
    rw [stoppedPathDist_def, hsu, hsv, supDistIcc_self, zero_add, abs_sub_comm]
    simpa [Real.dist_eq] using hvu)

private lemma continuous_vertPerturb_eval {t r : ℝ} (hr : r ∈ Icc 0 t)
    {G : ℝ → (ℝ → ℝ) → ℝ} (hG : IsStoppedContinuous t G) {y : ℝ → ℝ} (hy : IsCadlagIcc t y) :
    Continuous (fun e : ℝ ↦ G r (vertPerturb r e y)) := by
  rw [Metric.continuous_iff]; intro e₀ ε hε
  obtain ⟨δ, hδ, hloc⟩ := ((isStoppedContinuous_iff t G).mp hG).2 r hr (vertPerturb r e₀ y)
    (hy.vertPerturb r e₀) ε hε
  refine ⟨δ, hδ, fun e he ↦ ?_⟩
  have hdist : stoppedPathDist t r (vertPerturb r e₀ y) r (vertPerturb r e y) < δ := by
    rw [show vertPerturb r e y = vertPerturb r (e - e₀) (vertPerturb r e₀ y) by
      rw [vertPerturb_add, add_sub_cancel], stoppedPathDist_comm]
    exact (stoppedPathDist_vertPerturb_le (hr.1.trans hr.2) r (e - e₀)
      (hy.vertPerturb r e₀)).trans_lt (by simpa [Real.dist_eq, Real.norm_eq_abs] using he)
  rw [Real.dist_eq, abs_sub_comm]
  simpa [Real.norm_eq_abs] using hloc r hr (vertPerturb r e y) (hy.vertPerturb r e) hdist

private lemma hasDerivAt_vertPerturb {t r : ℝ} {G VG : ℝ → (ℝ → ℝ) → ℝ}
    (hVG : ∀ y', IsCadlagIcc t y' → HasVertDerivAt G ((1 : ℝ →L[ℝ] ℝ).smulRight (VG r y')) r y')
    {y : ℝ → ℝ} (hy : IsCadlagIcc t y) (e₀ : ℝ) :
    HasDerivAt (fun e : ℝ ↦ G r (vertPerturb r e y)) (VG r (vertPerturb r e₀ y)) e₀ := by
  have hf := ((hasVertDerivAt_iff G _ r (vertPerturb r e₀ y)).mp
    (hVG (vertPerturb r e₀ y) (hy.vertPerturb r e₀))).hasDerivAt
  simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul, one_mul] at hf
  let g : ℝ → ℝ := fun e ↦ e - e₀
  have hf' : HasDerivAt (fun e : ℝ ↦ G r (vertPerturb r e (vertPerturb r e₀ y)))
      (VG r (vertPerturb r e₀ y)) (g e₀) := by simpa [g] using hf
  simpa only [Function.comp_def, g, vertPerturb_add, add_sub_cancel, mul_one] using
    hf'.comp e₀ ((hasDerivAt_id e₀).sub_const e₀)

private lemma vertical_ibp_remainder {φ ψ ψ' : ℝ → ℝ} {Δ c : ℝ}
    (hφ : ∀ θ : ℝ, HasDerivAt φ (Δ * ψ θ) θ) (hψ : ∀ θ : ℝ, HasDerivAt ψ (Δ * ψ' θ) θ)
    (hψc : Continuous ψ) (hψ'c : Continuous ψ') :
    φ 1 - φ 0 - ((ψ 0 + ψ 1) / 2) * Δ = Δ ^ 2 * ∫ θ in (0 : ℝ)..1, (1 / 2 - θ) * (ψ' θ - c) := by
  have hftc : Δ * ∫ θ in (0 : ℝ)..1, ψ θ = φ 1 - φ 0 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hφ θ)
      ((continuous_const.mul hψc).intervalIntegrable 0 1)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun θ _ ↦ (hasDerivAt_id θ).sub_const (1 / 2)) (fun θ _ ↦ hψ θ)
    (continuous_const.intervalIntegrable 0 1) ((continuous_const.mul hψ'c).intervalIntegrable 0 1)
  dsimp only [id_eq] at hibp; simp only [one_mul] at hibp
  have h12 : ∫ θ in (0 : ℝ)..1, ((1 / 2 : ℝ) - θ) = 0 := by
    have h := intervalIntegral.integral_sub (f := fun _ ↦ (1 / 2 : ℝ)) (g := fun θ ↦ θ)
      (μ := volume) (continuous_const.intervalIntegrable 0 1) (continuous_id.intervalIntegrable 0 1)
    simp only [intervalIntegral.integral_const, smul_eq_mul, integral_id] at h; linarith
  have hsub := intervalIntegral.integral_sub
    (f := fun θ : ℝ ↦ (1 / 2 - θ) * ψ' θ) (g := fun θ : ℝ ↦ (1 / 2 - θ) * c)
    (μ := volume)
    (((continuous_const (y := (1 / 2 : ℝ))).sub continuous_id).mul hψ'c |>.intervalIntegrable 0 1)
    (((continuous_const (y := (1 / 2 : ℝ))).sub continuous_id).mul
      (continuous_const (y := c)) |>.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_mul_const, h12, zero_mul, sub_zero] at hsub
  calc φ 1 - φ 0 - ((ψ 0 + ψ 1) / 2) * Δ
      = -Δ * ∫ θ in (0 : ℝ)..1, (θ - 1 / 2) * (Δ * ψ' θ) := by rw [hibp, ← hftc]; ring
    _ = Δ ^ 2 * ∫ θ in (0 : ℝ)..1, (1 / 2 - θ) * ψ' θ := by
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
          congr 1; ext θ; ring
    _ = Δ ^ 2 * ∫ θ in (0 : ℝ)..1, (1 / 2 - θ) * (ψ' θ - c) := by
          rw [← hsub]; congr 1; exact intervalIntegral.integral_congr fun θ _ ↦ by ring

/-- **Functional Stratonovich Formula** (`stepStratonovichSum` convergence) under
`IsStoppedContinuous` on `F`, `DF`, `VF`, `V2F`, horizontal differentiability `HasHorizDerivOn`,
and vertical `C²` regularity on `(0, t]`. -/
theorem functional_stratonovich_stepSum {x : ℝ → ℝ} {V : StieltjesFunction ℝ} {t : ℝ}
    (ht : 0 ≤ t) {κ : Type*} {l : Filter κ} {M : κ → ℕ} {σ : ∀ k, Fin (M k + 1) → ℝ}
    (hX : HasPathwiseQuadVarAlong x V 0 t l σ)
    {F DF VF V2F : ℝ → (ℝ → ℝ) → ℝ}
    (hFc : IsStoppedContinuous t F) (hDFc : IsStoppedContinuous t DF)
    (hVFc : IsStoppedContinuous t VF) (hV2Fc : IsStoppedContinuous t V2F)
    (hDF : HasHorizDerivOn t F DF)
    (hVF : ∀ r ∈ Ioc 0 t, ∀ y, IsCadlagIcc t y →
      HasVertDerivAt F ((1 : ℝ →L[ℝ] ℝ).smulRight (VF r y)) r y)
    (hV2F : ∀ r ∈ Ioc 0 t, ∀ y, IsCadlagIcc t y →
      HasVertDerivAt VF ((1 : ℝ →L[ℝ] ℝ).smulRight (V2F r y)) r y) :
    Tendsto (fun k ↦ stepStratonovichSum VF x (σ k)) l
      (𝓝 (F t (stopPath t x) - F 0 (stopPath 0 x) - ∫ s in (0 : ℝ)..t, DF s (stopPath s x))) := by
  obtain ⟨hx_cont, _, ⟨hσ_mono, hσ_zero, hσ_last⟩, ⟨δ, hmesh, hδ⟩, _⟩ :=
    hasPathwiseQuadVarAlong_iff.mp hX
  have hx_cad := ContinuousOn.isCadlagIcc hx_cont
  have hterm : Tendsto (fun k ↦ F t (stepPathApprox x (σ k) (M k))) l
      (𝓝 (F t (stopPath t x))) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨η, hη, hloc⟩ := ((isStoppedContinuous_iff t F).mp hFc).2 t (right_mem_Icc.mpr ht) x
      hx_cad ε hε
    filter_upwards [(tendsto_supDistIcc_stepPathApprox_zero ht hx_cont hσ_mono hσ_zero hσ_last
      hmesh hδ).eventually (Metric.ball_mem_nhds 0 hη)] with k hk
    have hdist : stoppedPathDist t t x t (stepPathApprox x (σ k) (M k)) < η := by
      rw [stoppedPathDist_same_time, supDistIcc_congr (fun _ hr ↦ stopPath_eq_of_ge hr.2 x)
        (fun _ hr ↦ stopPath_eq_of_ge hr.2 _)]
      simpa [Real.dist_eq, abs_of_nonneg (supDistIcc_nonneg _ _ _)] using hk
    rw [Real.dist_eq, abs_sub_comm,
      ← hFc.isNonAnticipative.eq_stopPath (right_mem_Icc.mpr ht) hx_cad]
    simpa [Real.norm_eq_abs] using hloc t (right_mem_Icc.mpr ht) (stepPathApprox x (σ k) (M k))
      (stepPathApprox_isCadlagIcc hx_cad (σ k) (M k)) hdist
  have hA := (hterm.sub (tendsto_const_nhds (x := F 0 (stopPath 0 x)))).sub
    (tendsto_const_nhds (x := ∫ s in (0 : ℝ)..t, DF s (stopPath s x)))
  suffices hdiff : Tendsto (fun k ↦ (F t (stepPathApprox x (σ k) (M k)) - F 0 (stopPath 0 x) -
      ∫ s in (0 : ℝ)..t, DF s (stopPath s x)) - stepStratonovichSum VF x (σ k)) l (𝓝 0) by
    simpa using hA.sub hdiff
  rw [Metric.tendsto_nhds]; intro ε hε
  set Q := |V t - V 0|
  obtain ⟨η_H, hη_H, htube_H⟩ := stoppedContinuous_tube ht hx_cont hDFc
    (by positivity : 0 < ε / (3 * (t + 1)))
  obtain ⟨η_V, hη_V, htube_V⟩ := stoppedContinuous_tube ht hx_cont hV2Fc
    (by positivity : 0 < ε / (3 * (Q + 1)))
  obtain ⟨r_uc, hr_uc, huc⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hx_cont) (min (η_H / 2) (η_V / 2))
    (lt_min (half_pos hη_H) (half_pos hη_V))
  filter_upwards [hδ.eventually (Iio_mem_nhds hr_uc), (hX.tendsto_covariationSum_self ht).eventually
    (Metric.ball_mem_nhds (V t - V 0) (by positivity : (0 : ℝ) < 1))] with k hk_uc hqvk
  have hqvk_le : covariationSum x x (σ k) ≤ Q + 1 := by
    rw [Real.dist_eq] at hqvk
    linarith [le_abs_self (V t - V 0), le_abs_self (covariationSum x x (σ k) - (V t - V 0)),
      hqvk.le]
  have hmem (j : Fin (M k + 1)) := partition_mem_Icc (hσ_mono k) (hσ_zero k) (hσ_last k) j
  have hosc (u) (hu : u ∈ Icc 0 t) (v) (hv : v ∈ Icc 0 t) (huv : |u - v| ≤ δ k) :
      |x u - x v| ≤ min (η_H / 2) (η_V / 2) := by
    simpa [Real.dist_eq] using huc u hu v hv (by rw [Real.dist_eq]; exact huv.trans hk_uc.le)
  have htel : F t (stepPathApprox x (σ k) (M k)) - F 0 (stopPath 0 x) =
      ∑ i : Fin (M k), (F (σ k i.succ) (stepPathApprox x (σ k) (i.1 + 1)) -
        F (σ k i.castSucc) (stepPathApprox x (σ k) i.1)) := by
    have h0 : F (σ k 0) (stepPathApprox x (σ k) 0) = F 0 (stopPath 0 x) := by
      rw [hσ_zero k, stepPathApprox_zero, hσ_zero k]
    have hM : F (σ k (Fin.last (M k))) (stepPathApprox x (σ k) (M k)) =
        F t (stepPathApprox x (σ k) (M k)) := by rw [hσ_last k]
    rw [← h0, ← hM]; exact (Fin.sum_univ_succ_sub_castSucc
      fun j : Fin (M k + 1) ↦ F (σ k j) (stepPathApprox x (σ k) j.1)).symm
  have hint_split : ∫ s in (0 : ℝ)..t, DF s (stopPath s x) =
      ∑ i : Fin (M k), ∫ s in (σ k i.castSucc)..(σ k i.succ), DF s (stopPath s x) := by
    have h0_c : clampNode (σ k) 0 = 0 := by simpa [clampNode] using hσ_zero k
    have hM_c : clampNode (σ k) (M k) = t := by simpa [clampNode, Fin.last] using hσ_last k
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (a := clampNode (σ k))
      (n := M k) (μ := volume) (f := fun s ↦ DF s (stopPath s x)) fun j hj ↦
      ((continuousOn_eval_stopped ht hx_cont hDFc).mono (Icc_subset_Icc
        (h0_c ▸ clampNode_mono (hσ_mono k) (Nat.zero_le j))
        (hM_c ▸ clampNode_mono (hσ_mono k) (Nat.succ_le_of_lt hj)))).intervalIntegrable_of_Icc
          (clampNode_mono (hσ_mono k) (Nat.le_succ j))
    rw [h0_c, hM_c] at hadj; rw [← hadj, ← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun i _ ↦ by rw [clampNode_castSucc, clampNode_succ]
  have herr_i (i : Fin (M k)) :
      |(F (σ k i.succ) (stepPathApprox x (σ k) (i.1 + 1)) -
          F (σ k i.castSucc) (stepPathApprox x (σ k) i.1)) -
        (∫ s in (σ k i.castSucc)..(σ k i.succ), DF s (stopPath s x)) -
        ((VF (σ k i.succ) (stepPathApprox x (σ k) i.1) +
            VF (σ k i.succ) (stepPathApprox x (σ k) (i.1 + 1))) / 2) *
          (x (σ k i.succ) - x (σ k i.castSucc))| ≤
      (ε / (3 * (t + 1))) * (σ k i.succ - σ k i.castSucc) +
        (ε / (3 * (Q + 1))) * (x (σ k i.succ) - x (σ k i.castSucc)) ^ 2 := by
    let a := σ k i.castSucc; let b := σ k i.succ; let y := stepPathApprox x (σ k) i.1
    have hy_cad : IsCadlagIcc t y := stepPathApprox_isCadlagIcc hx_cad (σ k) i.1
    have hy_stop : stopPath a y = y := stopPath_stepPathApprox_castSucc x (σ k) i
    rcases eq_or_lt_of_le (hσ_mono k (Fin.castSucc_le_succ i)) with heq | hlt
    · have hy1 : stepPathApprox x (σ k) (i.1 + 1) = y := by
        rw [stepPathApprox_succ_fin, heq, sub_self, vertPerturb_zero, ← heq, hy_stop]
      change |(F b (stepPathApprox x (σ k) (i.1 + 1)) - F a y) -
        (∫ s in a..b, DF s (stopPath s x)) -
        ((VF b y + VF b (stepPathApprox x (σ k) (i.1 + 1))) / 2) * (x b - x a)| ≤ _
      simp only [a, b, y, hy1, heq, sub_self, intervalIntegral.integral_same, mul_zero, abs_zero]
      positivity
    · have ha_mem : a ∈ Icc 0 t := hmem i.castSucc
      have hb_mem : b ∈ Ioc 0 t := ⟨ha_mem.1.trans_lt hlt, (hmem i.succ).2⟩
      have hH_eq : F b y - F a y = ∫ u in a..b, DF u y := by
        refine (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hlt.le
          (continuousOn_stepPath_eval ha_mem.1 hb_mem.2 hFc hy_cad hy_stop) (fun u hu ↦ ?_)
          ((continuousOn_stepPath_eval ha_mem.1 hb_mem.2 hDFc hy_cad
            hy_stop).intervalIntegrable_of_Icc hlt.le)).symm
        have hy_u : stopPath u y = y := by
          rw [← hy_stop, stopPath_stopPath, min_eq_right hu.1.le, hy_stop]
        simpa only [hy_u] using ((hasHorizDerivOn_iff t F DF).mp hDF).2 u
          ⟨ha_mem.1.trans hu.1.le, hu.2.trans_le hb_mem.2⟩ y hy_cad
      have hH_err : |(F b y - F a y) - ∫ u in a..b, DF u (stopPath u x)| ≤
          (ε / (3 * (t + 1))) * (b - a) := by
        rw [hH_eq, ← intervalIntegral.integral_sub
          ((continuousOn_stepPath_eval ha_mem.1 hb_mem.2 hDFc hy_cad
            hy_stop).intervalIntegrable_of_Icc hlt.le)
          (((continuousOn_eval_stopped ht hx_cont hDFc).mono
            (Icc_subset_Icc ha_mem.1 (hmem i.succ).2)).intervalIntegrable_of_Icc hlt.le),
          ← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (3 * (t + 1)))
          fun u hu ↦ ?_).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hlt.le)])
        rw [Set.uIoc_of_le hlt.le] at hu
        have hu_m : u ∈ Icc 0 t := ⟨ha_mem.1.trans hu.1.le, hu.2.trans hb_mem.2⟩
        have hdist : stoppedPathDist t u x u y < η_H := by
          rw [stoppedPathDist_same_time]
          exact (supDistIcc_stopPath_stepPathApprox_le (by positivity) (hσ_mono k) (hσ_zero k)
            (hσ_last k) (hmesh k) hosc ht hx_cont ⟨hu.1.le, hu.2⟩).trans_lt
            ((min_le_left _ _).trans_lt (half_lt_self hη_H))
        rw [Real.norm_eq_abs, abs_sub_comm, ← hDFc.isNonAnticipative.eq_stopPath hu_m hx_cad]
        exact (htube_H u hu_m u hu_m y hy_cad hdist).le
      have hV_err : |(F b (stepPathApprox x (σ k) (i.1 + 1)) - F b y) -
          ((VF b y + VF b (stepPathApprox x (σ k) (i.1 + 1))) / 2) * (x b - x a)| ≤
          (ε / (3 * (Q + 1))) * (x b - x a) ^ 2 := by
        let Δ := x b - x a
        let φ : ℝ → ℝ := fun θ ↦ F b (vertPerturb b (θ * Δ) y)
        let ψ : ℝ → ℝ := fun θ ↦ VF b (vertPerturb b (θ * Δ) y)
        let ψ' : ℝ → ℝ := fun θ ↦ V2F b (vertPerturb b (θ * Δ) y)
        have hφ (θ : ℝ) : HasDerivAt φ (Δ * ψ θ) θ := by
          simpa only [φ, ψ, Function.comp_def, id_eq, mul_one, mul_comm _ Δ] using
            (hasDerivAt_vertPerturb (fun y' hy' ↦ hVF b hb_mem y' hy') hy_cad (θ * Δ)).comp θ
              ((hasDerivAt_id θ).mul_const Δ)
        have hψ (θ : ℝ) : HasDerivAt ψ (Δ * ψ' θ) θ := by
          simpa only [ψ, ψ', Function.comp_def, id_eq, mul_one, mul_comm _ Δ] using
            (hasDerivAt_vertPerturb (fun y' hy' ↦ hV2F b hb_mem y' hy') hy_cad (θ * Δ)).comp θ
              ((hasDerivAt_id θ).mul_const Δ)
        have hibp := vertical_ibp_remainder (φ := φ) (ψ := ψ) (ψ' := ψ') (c := V2F b x) hφ hψ
          ((continuous_vertPerturb_eval ⟨hb_mem.1.le, hb_mem.2⟩ hVFc hy_cad).comp
            (continuous_id.mul continuous_const))
          ((continuous_vertPerturb_eval ⟨hb_mem.1.le, hb_mem.2⟩ hV2Fc hy_cad).comp
            (continuous_id.mul continuous_const))
        have hy0 : vertPerturb b (0 * Δ) y = y := by
          rw [zero_mul, vertPerturb_zero, stopPath_stepPathApprox_succ x (hσ_mono k) i]
        have hy1 : vertPerturb b (1 * Δ) y = stepPathApprox x (σ k) (i.1 + 1) := by
          rw [one_mul, stepPathApprox_succ_fin]
        have hrew : (F b (stepPathApprox x (σ k) (i.1 + 1)) - F b y) -
            ((VF b y + VF b (stepPathApprox x (σ k) (i.1 + 1))) / 2) * Δ =
            Δ ^ 2 * ∫ θ in (0 : ℝ)..1, (1 / 2 - θ) * (ψ' θ - V2F b x) := by
          have h := hibp; change φ 1 - φ 0 - ((ψ 0 + ψ 1) / 2) * Δ = _ at h
          dsimp only [φ, ψ] at h; rwa [hy0, hy1] at h
        have hbound : ∀ θ ∈ Ι (0 : ℝ) 1, ‖(1 / 2 - θ) * (ψ' θ - V2F b x)‖ ≤ ε / (3 * (Q + 1)) := by
          intro θ hθ; rw [Set.uIoc_of_le zero_le_one] at hθ
          have hdist := (stoppedPathDist_vertPerturb_stepPathApprox_le (by positivity)
            (hσ_mono k) (hσ_zero k) (hσ_last k) (hmesh k) hosc ht hx_cont i
            ⟨hθ.1.le, hθ.2⟩).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hη_V))
          have hdiff := htube_V b (hmem i.succ) b (hmem i.succ) _
            (hy_cad.vertPerturb b (θ * Δ)) hdist
          have hwt : |1 / 2 - θ| ≤ 1 := abs_le.mpr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
          rw [Real.norm_eq_abs, abs_mul, abs_sub_comm (ψ' θ) (V2F b x)]
          exact (mul_le_mul hwt hdiff.le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        rw [hrew, abs_mul, abs_of_nonneg (sq_nonneg Δ), ← Real.norm_eq_abs]
        refine (mul_le_mul_of_nonneg_left ((intervalIntegral.norm_integral_le_of_norm_le_const
          hbound).trans_eq (by simp)) (sq_nonneg Δ)).trans_eq (mul_comm _ _)
      calc |(F b (stepPathApprox x (σ k) (i.1 + 1)) - F a y) -
            (∫ s in a..b, DF s (stopPath s x)) -
            ((VF b y + VF b (stepPathApprox x (σ k) (i.1 + 1))) / 2) * (x b - x a)|
          = |((F b y - F a y) - ∫ s in a..b, DF s (stopPath s x)) +
              ((F b (stepPathApprox x (σ k) (i.1 + 1)) - F b y) -
                ((VF b y + VF b (stepPathApprox x (σ k) (i.1 + 1))) / 2) * (x b - x a))| := by
            congr 1; ring
        _ ≤ (ε / (3 * (t + 1))) * (b - a) + (ε / (3 * (Q + 1))) * (x b - x a) ^ 2 :=
            (abs_add_le _ _).trans (add_le_add hH_err hV_err)
  rw [Real.dist_eq, sub_zero, htel, hint_split, stepStratonovichSum_def, ← sum_sub_distrib,
    ← sum_sub_distrib]
  calc |∑ i : Fin (M k), _| ≤ ∑ i : Fin (M k), |_| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (M k), ((ε / (3 * (t + 1))) * (σ k i.succ - σ k i.castSucc) +
          (ε / (3 * (Q + 1))) * (x (σ k i.succ) - x (σ k i.castSucc)) ^ 2) :=
        sum_le_sum fun i _ ↦ herr_i i
    _ = (ε / (3 * (t + 1))) * t + (ε / (3 * (Q + 1))) * covariationSum x x (σ k) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, Fin.sum_univ_succ_sub_castSucc (σ k),
          hσ_last k, hσ_zero k, sub_zero, covariationSum_self]
    _ ≤ (ε / (3 * (t + 1))) * t + (ε / (3 * (Q + 1))) * (Q + 1) := by gcongr
    _ < ε := by
        have h1 : (ε / (3 * (t + 1))) * t < ε / 3 := by
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) three_pos]; nlinarith
        have h2 : (ε / (3 * (Q + 1))) * (Q + 1) = ε / 3 := by
          have hQ1 : Q + 1 ≠ 0 := by positivity
          field_simp [hQ1]
        linarith

end PathwiseStratonovichIntegral

/-! ### 3. Functional Stratonovich Formula, BV Identification, and `C²(ℝ)` Chain Rule -/

section FunctionalStratonovichFormula

/-- **Functional Stratonovich Formula** (`HasPathwiseStratonovichIntegral` form) on `[0, t]`
(`t ≤ T`) for a Föllmer integrator `HasFollmerQuadVar x V T t l τ`. -/
theorem hasPathwiseStratonovichIntegral_of_hasFollmerQuadVar {x V : ℝ → ℝ} {T t : ℝ}
    {κ : Type*} {l : Filter κ} [l.NeBot] {M : κ → ℕ} {τ : ∀ k, Fin (M k + 1) → ℝ}
    (hX : HasFollmerQuadVar x V T t l τ) {F DF VF V2F : ℝ → (ℝ → ℝ) → ℝ}
    (hFc : IsStoppedContinuous T F) (hDFc : IsStoppedContinuous T DF)
    (hVFc : IsStoppedContinuous T VF) (hV2Fc : IsStoppedContinuous T V2F)
    (hDF : HasHorizDerivOn T F DF)
    (hVF : HasVertDerivOnPos T F (fun r y ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (VF r y)))
    (hV2F : HasVertDerivOnPos T VF (fun r y ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (V2F r y))) :
    HasPathwiseStratonovichIntegral VF x t l τ
      (F t (stopPath t x) - F 0 (stopPath 0 x) - ∫ s in (0 : ℝ)..t, DF s (stopPath s x)) := by
  have ht : t ∈ Icc 0 T := ⟨hX.nonneg, hX.le_horizon⟩
  have hfs := functional_stratonovich_stepSum hX.nonneg hX.hasPathwiseQuadVarAlong
    (hFc.comp_stopPath ht) (hDFc.comp_stopPath ht) (hVFc.comp_stopPath ht)
    (hV2Fc.comp_stopPath ht) (hDF.comp_stopPath ht)
    (fun r hr y hy ↦ (hVF.comp_stopPath ht).hasVertDerivAt hr hy)
    (fun r hr y hy ↦ (hV2F.comp_stopPath ht).hasVertDerivAt hr hy)
  have hlim : (F t (stopPath t (stopPath t x)) - F 0 (stopPath t (stopPath 0 x)) -
      ∫ s in (0 : ℝ)..t, DF s (stopPath t (stopPath s x))) =
      F t (stopPath t x) - F 0 (stopPath 0 x) - ∫ s in (0 : ℝ)..t, DF s (stopPath s x) := by
    rw [stopPath_stopPath, min_self, stopPath_stopPath, min_eq_right hX.nonneg]
    congr 1; exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hX.nonneg] at hs; rw [stopPath_stopPath, min_eq_right hs.2]
  rw [hlim] at hfs; refine hfs.congr fun k ↦ ?_
  rw [stepStratonovichSum_def, stepStratonovichSum_def]; refine sum_congr rfl fun i _ ↦ ?_
  rw [stopPath_stepPathApprox_of_ge x (by rw [stoppedPartition_apply]; exact min_le_right _ t),
    stopPath_stepPathApprox_of_ge x (by rw [stoppedPartition_apply]; exact min_le_right _ t)]

/-- **Functional Stratonovich Formula** for any witnessed regularity bundle
`HasDupireDerivsPos T 1 2 F D` on a Föllmer integrator `x ∈ Ω^Π_t`. -/
theorem functional_stratonovich_of_hasFollmerQuadVar {x V : ℝ → ℝ} {T t : ℝ}
    {κ : Type*} {l : Filter κ} [l.NeBot] {M : κ → ℕ} {τ : ∀ k, Fin (M k + 1) → ℝ}
    (hX : HasFollmerQuadVar x V T t l τ) {F : ℝ → (ℝ → ℝ) → ℝ}
    {D : List Bool → ℝ → (ℝ → ℝ) → ℝ} (hD : HasDupireDerivsPos T 1 2 F D) :
    F t (stopPath t x) = F 0 (stopPath 0 x) + (∫ s in (0 : ℝ)..t, D [false] s (stopPath s x)) +
      pathwiseStratonovichIntegral (D [true]) x t l τ := by
  have hint := hasPathwiseStratonovichIntegral_of_hasFollmerQuadVar hX
    (hD.nil_eq ▸ hD.isStoppedContinuous (α := []) (by simp) (by simp))
    (hD.isStoppedContinuous (α := [false]) (by simp) (by simp))
    (hD.isStoppedContinuous (α := [true]) (by simp) (by simp))
    (hD.isStoppedContinuous (α := [true, true]) (by simp) (by simp))
    (hD.nil_eq ▸ hD.hasHorizDerivOn (α := []) (by simp) (by simp))
    (hD.nil_eq ▸ hD.hasVertDerivOnPos (α := []) (by simp) (by simp))
    (hD.hasVertDerivOnPos (α := [true]) (by simp) (by simp))
  linarith [hint.eq]

/-- **Functional Stratonovich Formula** (`HasPathwiseStratonovichIntegral` form) for
`F ∈ C^{1,2}(Λ_T)` using canonical iterated Dupire derivatives `horizDeriv` and `unitVertDeriv`. -/
theorem IsDupireCClass.hasPathwiseStratonovichIntegral {x V : ℝ → ℝ} {T t : ℝ}
    {κ : Type*} {l : Filter κ} [l.NeBot] {M : κ → ℕ} {τ : ∀ k, Fin (M k + 1) → ℝ}
    (hX : HasFollmerQuadVar x V T t l τ) {F : ℝ → (ℝ → ℝ) → ℝ} (hF : IsDupireCClass T 1 2 F) :
    HasPathwiseStratonovichIntegral (unitVertDeriv F) x t l τ
      (F t (stopPath t x) - F 0 (stopPath 0 x) -
        ∫ s in (0 : ℝ)..t, horizDeriv T F s (stopPath s x)) := by
  have hD := hF.hasDupireDerivsPos
  have h0 := hD.isStoppedContinuous (α := []) (by simp) (by simp)
  have h1 := hD.isStoppedContinuous (α := [false]) (by simp) (by simp)
  have h2 := hD.isStoppedContinuous (α := [true]) (by simp) (by simp)
  have h3 := hD.isStoppedContinuous (α := [true, true]) (by simp) (by simp)
  have h4 := hD.hasHorizDerivOn (α := []) (by simp) (by simp)
  have h5 := hD.hasVertDerivOnPos (α := []) (by simp) (by simp)
  have h6 := hD.hasVertDerivOnPos (α := [true]) (by simp) (by simp)
  rw [iterDupireDeriv_nil] at h0 h4 h5
  rw [iterDupireDeriv_false_cons, iterDupireDeriv_nil] at h1 h4
  rw [iterDupireDeriv_true_cons, iterDupireDeriv_nil] at h2 h5 h6
  exact hasPathwiseStratonovichIntegral_of_hasFollmerQuadVar hX h0 h1 h2 h3 h4 h5 h6

/-- **Functional Stratonovich Formula**: for `F ∈ C^{1,2}(Λ_T)` and `HasFollmerQuadVar x V T t l τ`,
`F t (stopPath t x) = F 0 (stopPath 0 x) + ∫_0^t Δ_t F(s, x_s) ds + ∫_0^t Δ_x F(s, x_s) ∘ dx_s`. -/
theorem functional_stratonovich {x V : ℝ → ℝ} {T t : ℝ}
    {κ : Type*} {l : Filter κ} [l.NeBot] {M : κ → ℕ} {τ : ∀ k, Fin (M k + 1) → ℝ}
    (hX : HasFollmerQuadVar x V T t l τ) {F : ℝ → (ℝ → ℝ) → ℝ} (hF : IsDupireCClass T 1 2 F) :
    F t (stopPath t x) = F 0 (stopPath 0 x) +
      (∫ s in (0 : ℝ)..t, horizDeriv T F s (stopPath s x)) +
      pathwiseStratonovichIntegral (unitVertDeriv F) x t l τ := by
  simpa only [iterDupireDeriv_false_cons, iterDupireDeriv_true_cons, iterDupireDeriv_nil] using
    functional_stratonovich_of_hasFollmerQuadVar hX hF.hasDupireDerivsPos

private lemma eVariationOn_sum_abs_le {x : ℝ → ℝ} {t : ℝ} (hx_bv : BoundedVariationOn x (Icc 0 t))
    {M : ℕ} {σ : Fin (M + 1) → ℝ} (hσ_mono : Monotone σ) (hσ_mem : ∀ j, σ j ∈ Icc 0 t) :
    ∑ i : Fin M, |x (σ i.succ) - x (σ i.castSucc)| ≤ (eVariationOn x (Icc 0 t)).toReal := by
  have hreal := ENNReal.toReal_mono hx_bv
    (eVariationOn.sum_le (f := x) (s := Icc 0 t) (n := M) (clampNode_mono hσ_mono) fun m ↦
      hσ_mem _)
  rw [ENNReal.toReal_sum (fun _ _ ↦ edist_ne_top _ _), ← Fin.sum_univ_eq_sum_range] at hreal
  refine (sum_le_sum fun i _ ↦ ?_).trans hreal
  rw [clampNode_succ, clampNode_castSucc, edist_dist, Real.dist_eq,
    ENNReal.toReal_ofReal (abs_nonneg _)]

private lemma tendsto_rightTaggedSum_of_boundedVariationOn {x f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hx_cont : ContinuousOn x (Icc 0 t)) (hx_bv : BoundedVariationOn x (Icc 0 t))
    (hf : ContinuousOn f (Icc 0 t)) {κ : Type*} {l : Filter κ} {M : κ → ℕ}
    {σ : ∀ k, Fin (M k + 1) → ℝ} (hσ_mono : ∀ k, Monotone (σ k)) (hσ_zero : ∀ k, σ k 0 = 0)
    (hσ_last : ∀ k, σ k (Fin.last (M k)) = t)
    {δ : κ → ℝ} (hmesh : ∀ k (i : Fin (M k)), σ k i.succ - σ k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i : Fin (M k), f (σ k i.succ) * (x (σ k i.succ) - x (σ k i.castSucc)))
      l (𝓝 (∫ᵛ s in Ioc 0 t, f s ∂[ContinuousLinearMap.mul ℝ ℝ; hx_bv.vectorMeasureIcc ht])) := by
  let g := Set.IccExtend ht (x ∘ Subtype.val)
  have hgr : ∀ s ∈ Icc 0 t, ContinuousWithinAt g (Ici s) s := fun s _ ↦
    ((continuousOn_iff_continuous_domRestrict.mp hx_cont).comp
      (continuous_projIcc (h := ht))).continuousAt.continuousWithinAt
  have hlim := (hx_bv.IccExtend ht).tendsto_sum_tagged_sub hf hgr (ContinuousLinearMap.mul ℝ ℝ)
    (n := M) (fun k ↦ clampNode_mono (hσ_mono k))
    (fun k ↦ by simpa [clampNode] using hσ_zero k)
    (fun k ↦ by rw [clampNode_of_le (σ k) le_rfl]; exact hσ_last k)
    (fun k i _ ↦ ⟨clampNode_mono (hσ_mono k) (Nat.le_succ i), le_rfl⟩)
    (fun k i hi ↦ by
      rw [clampNode_succ (σ k) ⟨i, hi⟩, clampNode_castSucc (σ k) ⟨i, hi⟩]
      exact hmesh k ⟨i, hi⟩) hδ
  have hint_eq :
      ∫ᵛ s in Ioc 0 t, f s ∂[ContinuousLinearMap.mul ℝ ℝ; (hx_bv.IccExtend ht).vectorMeasure] =
      ∫ᵛ s in Ioc 0 t, f s ∂[ContinuousLinearMap.mul ℝ ℝ; hx_bv.vectorMeasureIcc ht] := by
    rw [← hx_bv.vectorMeasureIcc_def ht, hx_bv.vectorMeasureIcc_restrict ht]
  rw [hint_eq] at hlim; refine hlim.congr fun k ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range]; refine sum_congr rfl fun i _ ↦ ?_
  have hmem := partition_mem_Icc (hσ_mono k) (hσ_zero k) (hσ_last k)
  rw [clampNode_succ, clampNode_castSucc, ContinuousLinearMap.mul_apply']
  simp only [IccExtend_of_mem ht _ (hmem i.succ), IccExtend_of_mem ht _ (hmem i.castSucc),
    Function.comp_apply]

/-- For a continuous bounded-variation path `x` on `[0, t]` and continuous `f : ℝ → ℝ`,
`stratonovichSum f x (σ k)` converges to the vector-Stieltjes integral
`∫ᵛ s in Ioc 0 t, f s ∂[ContinuousLinearMap.mul ℝ ℝ; hx_bv.vectorMeasureIcc ht]`. -/
theorem tendsto_stratonovichSum_of_continuousOn_boundedVariationOn {x f : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hx_cont : ContinuousOn x (Icc 0 t)) (hx_bv : BoundedVariationOn x (Icc 0 t))
    (hf : ContinuousOn f (Icc 0 t)) {κ : Type*} {l : Filter κ} {M : κ → ℕ}
    {σ : ∀ k, Fin (M k + 1) → ℝ} (hσ_mono : ∀ k, Monotone (σ k)) (hσ_zero : ∀ k, σ k 0 = 0)
    (hσ_last : ∀ k, σ k (Fin.last (M k)) = t)
    {δ : κ → ℝ} (hmesh : ∀ k (i : Fin (M k)), σ k i.succ - σ k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ stratonovichSum f x (σ k)) l
      (𝓝 (∫ᵛ s in Ioc 0 t, f s ∂[ContinuousLinearMap.mul ℝ ℝ; hx_bv.vectorMeasureIcc ht])) := by
  have hright := tendsto_rightTaggedSum_of_boundedVariationOn ht hx_cont hx_bv hf
    hσ_mono hσ_zero hσ_last hmesh hδ
  suffices herr : Tendsto (fun k ↦ stratonovichSum f x (σ k) -
      ∑ i : Fin (M k), f (σ k i.succ) * (x (σ k i.succ) - x (σ k i.castSucc))) l (𝓝 0) by
    simpa using hright.add herr
  rw [Metric.tendsto_nhds]; intro ε hε
  set V := (eVariationOn x (Icc 0 t)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  obtain ⟨r, hr, huc⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) (ε / (V + 1)) (by positivity)
  filter_upwards [hδ.eventually (Iio_mem_nhds hr)] with k hk
  have hmem := partition_mem_Icc (hσ_mono k) (hσ_zero k) (hσ_last k)
  rw [Real.dist_eq, sub_zero, stratonovichSum_eq_midpoint, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans_lt ?_
  calc ∑ i : Fin (M k), |((f (σ k i.castSucc) + f (σ k i.succ)) / 2) *
          (x (σ k i.succ) - x (σ k i.castSucc)) -
          f (σ k i.succ) * (x (σ k i.succ) - x (σ k i.castSucc))|
      ≤ ∑ i : Fin (M k), (ε / (V + 1)) * |x (σ k i.succ) - x (σ k i.castSucc)| := by
          refine sum_le_sum fun i _ ↦ ?_
          rw [← sub_mul, abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have hf_i : |f (σ k i.castSucc) - f (σ k i.succ)| ≤ ε / (V + 1) := by
            simpa [Real.dist_eq] using huc _ (hmem i.castSucc) _ (hmem i.succ) (by
              rw [Real.dist_eq, abs_sub_comm,
                abs_of_nonneg (sub_nonneg.mpr (hσ_mono k (Fin.castSucc_le_succ i)))]
              exact (hmesh k i).trans hk.le)
          rw [show (f (σ k i.castSucc) + f (σ k i.succ)) / 2 - f (σ k i.succ) =
            (f (σ k i.castSucc) - f (σ k i.succ)) / 2 by ring,
            abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
          linarith [hf_i, show (0 : ℝ) ≤ ε / (V + 1) by positivity]
    _ ≤ (ε / (V + 1)) * V := by
          rw [← mul_sum]; exact mul_le_mul_of_nonneg_left
            (eVariationOn_sum_abs_le hx_bv (hσ_mono k) hmem) (by positivity)
    _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith

/-- For a continuous bounded-variation path `x` on `[0, t]`, `stepStratonovichSum G x (σ k)`
converges to the vector-Stieltjes integral against `hx_bv.vectorMeasureIcc ht`. -/
theorem tendsto_stepStratonovichSum_of_boundedVariationOn {x : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hx_cont : ContinuousOn x (Icc 0 t)) (hx_bv : BoundedVariationOn x (Icc 0 t))
    {G : ℝ → (ℝ → ℝ) → ℝ} (hG : IsStoppedContinuous t G) {κ : Type*} {l : Filter κ}
    {M : κ → ℕ} {σ : ∀ k, Fin (M k + 1) → ℝ} (hσ_mono : ∀ k, Monotone (σ k))
    (hσ_zero : ∀ k, σ k 0 = 0) (hσ_last : ∀ k, σ k (Fin.last (M k)) = t)
    {δ : κ → ℝ} (hmesh : ∀ k (i : Fin (M k)), σ k i.succ - σ k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ stepStratonovichSum G x (σ k)) l
      (𝓝 (∫ᵛ s in Ioc 0 t, G s (stopPath s x) ∂[ContinuousLinearMap.mul ℝ ℝ;
        hx_bv.vectorMeasureIcc ht])) := by
  have hx_cad := ContinuousOn.isCadlagIcc hx_cont
  have hright := tendsto_rightTaggedSum_of_boundedVariationOn ht hx_cont hx_bv
    (continuousOn_eval_stopped ht hx_cont hG) hσ_mono hσ_zero hσ_last hmesh hδ
  suffices herr : Tendsto (fun k ↦ stepStratonovichSum G x (σ k) - ∑ i : Fin (M k),
      G (σ k i.succ) (stopPath (σ k i.succ) x) * (x (σ k i.succ) - x (σ k i.castSucc))) l
      (𝓝 0) by
    simpa using hright.add herr
  rw [Metric.tendsto_nhds]; intro ε hε
  set V := (eVariationOn x (Icc 0 t)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  obtain ⟨η, hη, htube⟩ := stoppedContinuous_tube ht hx_cont hG (by positivity : 0 < ε / (V + 1))
  obtain ⟨r, hr, huc⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hx_cont) (η / 2) (half_pos hη)
  filter_upwards [hδ.eventually (Iio_mem_nhds hr)] with k hk
  have hmem := partition_mem_Icc (hσ_mono k) (hσ_zero k) (hσ_last k)
  have hosc (u) (hu : u ∈ Icc 0 t) (v) (hv : v ∈ Icc 0 t) (huv : |u - v| ≤ δ k) :
      |x u - x v| ≤ η / 2 := by
    simpa [Real.dist_eq] using huc u hu v hv (by rw [Real.dist_eq]; exact huv.trans hk.le)
  have hterm (i : Fin (M k)) :
      |(G (σ k i.succ) (stepPathApprox x (σ k) i.1) +
          G (σ k i.succ) (stepPathApprox x (σ k) (i.1 + 1))) / 2 -
        G (σ k i.succ) (stopPath (σ k i.succ) x)| ≤ ε / (V + 1) := by
    have hd0 : stoppedPathDist t (σ k i.succ) x (σ k i.succ) (stepPathApprox x (σ k) i.1) < η := by
      have h0 := stoppedPathDist_vertPerturb_stepPathApprox_le (half_pos hη).le (hσ_mono k)
        (hσ_zero k) (hσ_last k) (hmesh k) hosc ht hx_cont i (left_mem_Icc.mpr zero_le_one)
      simpa [zero_smul, vertPerturb_zero, stopPath_stepPathApprox_succ x (hσ_mono k) i] using
        h0.trans_lt (half_lt_self hη)
    have hd1 : stoppedPathDist t (σ k i.succ) x (σ k i.succ)
        (stepPathApprox x (σ k) (i.1 + 1)) < η := by
      have h1 := stoppedPathDist_vertPerturb_stepPathApprox_le (half_pos hη).le (hσ_mono k)
        (hσ_zero k) (hσ_last k) (hmesh k) hosc ht hx_cont i (right_mem_Icc.mpr zero_le_one)
      simpa [one_smul, ← stepPathApprox_succ_fin] using h1.trans_lt (half_lt_self hη)
    have ht0 := htube (σ k i.succ) (hmem i.succ) (σ k i.succ) (hmem i.succ) _
      (stepPathApprox_isCadlagIcc hx_cad _ _) hd0
    have ht1 := htube (σ k i.succ) (hmem i.succ) (σ k i.succ) (hmem i.succ) _
      (stepPathApprox_isCadlagIcc hx_cad _ _) hd1
    rw [← hG.isNonAnticipative.eq_stopPath (hmem i.succ) hx_cad]
    rw [show (G (σ k i.succ) (stepPathApprox x (σ k) i.1) +
        G (σ k i.succ) (stepPathApprox x (σ k) (i.1 + 1))) / 2 - G (σ k i.succ) x =
      ((G (σ k i.succ) (stepPathApprox x (σ k) i.1) - G (σ k i.succ) x) +
        (G (σ k i.succ) (stepPathApprox x (σ k) (i.1 + 1)) - G (σ k i.succ) x)) / 2 by ring,
      abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    linarith [abs_add_le (G (σ k i.succ) (stepPathApprox x (σ k) i.1) - G (σ k i.succ) x)
      (G (σ k i.succ) (stepPathApprox x (σ k) (i.1 + 1)) - G (σ k i.succ) x),
      abs_sub_comm (G (σ k i.succ) (stepPathApprox x (σ k) i.1)) (G (σ k i.succ) x) ▸ ht0,
      abs_sub_comm (G (σ k i.succ) (stepPathApprox x (σ k) (i.1 + 1))) (G (σ k i.succ) x) ▸ ht1,
      show (0 : ℝ) ≤ ε / (V + 1) by positivity]
  rw [Real.dist_eq, sub_zero, stepStratonovichSum_def, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans_lt ?_
  calc ∑ i : Fin (M k), |((G (σ k i.succ) (stepPathApprox x (σ k) i.1) +
          G (σ k i.succ) (stepPathApprox x (σ k) (i.1 + 1))) / 2) *
          (x (σ k i.succ) - x (σ k i.castSucc)) -
          G (σ k i.succ) (stopPath (σ k i.succ) x) * (x (σ k i.succ) - x (σ k i.castSucc))|
      ≤ ∑ i : Fin (M k), (ε / (V + 1)) * |x (σ k i.succ) - x (σ k i.castSucc)| :=
          sum_le_sum fun i _ ↦ by
            rw [← sub_mul, abs_mul]; exact mul_le_mul_of_nonneg_right (hterm i) (abs_nonneg _)
    _ ≤ (ε / (V + 1)) * V := by
          rw [← mul_sum]; exact mul_le_mul_of_nonneg_left
            (eVariationOn_sum_abs_le hx_bv (hσ_mono k) hmem) (by positivity)
    _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith

/-- For a continuous bounded-variation path `x` on `[0, t]`, `HasPathwiseStratonovichIntegral`
coincides with the vector-Stieltjes integral against `hx_bv.vectorMeasureIcc ht`. -/
theorem hasPathwiseStratonovichIntegral_of_boundedVariationOn {x : ℝ → ℝ} {T t : ℝ} (ht : 0 ≤ t)
    (htT : t ≤ T) (hx_cont : ContinuousOn x (Icc 0 t)) (hx_bv : BoundedVariationOn x (Icc 0 t))
    {G : ℝ → (ℝ → ℝ) → ℝ} (hG : IsStoppedContinuous T G) {κ : Type*} {l : Filter κ}
    {M : κ → ℕ} {τ : ∀ k, Fin (M k + 1) → ℝ} (hτ_mono : ∀ k, Monotone (τ k))
    (hτ_zero : ∀ k, τ k 0 = 0) (hτ_last : ∀ k, τ k (Fin.last (M k)) = T)
    {δ : κ → ℝ} (hmesh : ∀ k (i : Fin (M k)), τ k i.succ - τ k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    HasPathwiseStratonovichIntegral G x t l τ
      (∫ᵛ s in Ioc 0 t, G s (stopPath s x) ∂[ContinuousLinearMap.mul ℝ ℝ;
        hx_bv.vectorMeasureIcc ht]) := by
  have htI : t ∈ Icc 0 T := ⟨ht, htT⟩
  have hlim := tendsto_stepStratonovichSum_of_boundedVariationOn ht hx_cont hx_bv
    (hG.comp_stopPath htI) (fun k ↦ Monotone.stoppedPartition (hτ_mono k))
    (fun k ↦ by rw [stoppedPartition_zero (hτ_zero k ▸ ht), hτ_zero k])
    (fun k ↦ stoppedPartition_last (hτ_last k ▸ htT))
    (fun k i ↦ stoppedPartition_mesh_le (hτ_mono k) (hmesh k) i) hδ
  have heq : (∫ᵛ s in Ioc 0 t, G s (stopPath t (stopPath s x)) ∂[ContinuousLinearMap.mul ℝ ℝ;
      hx_bv.vectorMeasureIcc ht]) =
      ∫ᵛ s in Ioc 0 t, G s (stopPath s x) ∂[ContinuousLinearMap.mul ℝ ℝ;
        hx_bv.vectorMeasureIcc ht] :=
    MeasureTheory.VectorMeasure.setIntegral_congr_fun fun s hs ↦ by
      rw [stopPath_stopPath, min_eq_right hs.2]
  rw [heq] at hlim; refine hlim.congr fun k ↦ ?_
  rw [stepStratonovichSum_def, stepStratonovichSum_def]; refine sum_congr rfl fun i _ ↦ ?_
  rw [stopPath_stepPathApprox_of_ge x (by rw [stoppedPartition_apply]; exact min_le_right _ t),
    stopPath_stepPathApprox_of_ge x (by rw [stoppedPartition_apply]; exact min_le_right _ t)]

/-- **Bounded-variation Functional Stratonovich Formula** (partition-independent): if `x` is
continuous of bounded variation on `[0, t]` (`t ≤ T`) and `HasDupireDerivsPos T 1 2 F D`, then
`F t (stopPath t x) - F 0 (stopPath 0 x) - ∫_0^t D [false] s (stopPath s x) ds` equals the
vector-Stieltjes integral `∫ᵛ s in Ioc 0 t, D [true] s (stopPath s x) d(dx_s)`. -/
theorem functional_stratonovich_boundedVariationOn {x : ℝ → ℝ} {T t : ℝ} (ht : 0 ≤ t)
    (htT : t ≤ T) (hx_cont : ContinuousOn x (Icc 0 t)) (hx_bv : BoundedVariationOn x (Icc 0 t))
    {F : ℝ → (ℝ → ℝ) → ℝ} {D : List Bool → ℝ → (ℝ → ℝ) → ℝ}
    (hD : HasDupireDerivsPos T 1 2 F D) :
    F t (stopPath t x) = F 0 (stopPath 0 x) + (∫ s in (0 : ℝ)..t, D [false] s (stopPath s x)) +
      ∫ᵛ s in Ioc 0 t, D [true] s (stopPath s x) ∂[ContinuousLinearMap.mul ℝ ℝ;
        hx_bv.vectorMeasureIcc ht] := by
  have hT : 0 ≤ T := ht.trans htT
  let τ (k : ℕ) (i : Fin ((k + 1) + 1)) : ℝ := (i : ℝ) * T / ((k + 1 : ℕ) : ℝ)
  have hτ : ∀ k, Monotone (τ k) ∧ τ k 0 = 0 ∧ τ k (Fin.last (k + 1)) = T := fun k ↦
    ⟨fun i j hij ↦ by dsimp only [τ]; gcongr; exact Nat.cast_le.mpr hij, by simp [τ], by
      dsimp only [τ]; rw [Fin.val_last]
      exact mul_div_cancel_left₀ T (Nat.cast_ne_zero.mpr (Nat.add_one_ne_zero k))⟩
  have hmesh (k : ℕ) (i : Fin (k + 1)) : τ k i.succ - τ k i.castSucc ≤ T / ((k + 1 : ℕ) : ℝ) := by
    dsimp only [τ]
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring_nf; rfl
  have hδ : Tendsto (fun k : ℕ ↦ T / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (Filter.tendsto_add_atTop_iff_nat (f := fun k : ℕ ↦ T / (k : ℝ)) 1).mpr
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hX := hasFollmerQuadVar_of_boundedVariationOn ht htT hx_cont hx_bv hτ hmesh hδ
  have hint := hasPathwiseStratonovichIntegral_of_boundedVariationOn ht htT hx_cont hx_bv
    (hD.isStoppedContinuous (α := [true]) (by simp) (by simp))
    (fun k ↦ (hτ k).1) (fun k ↦ (hτ k).2.1) (fun k ↦ (hτ k).2.2) hmesh hδ
  rw [functional_stratonovich_of_hasFollmerQuadVar hX hD, hint.eq]

/-- Convergence of classical `stratonovichSum (fun s ↦ G s (stopPath s x)) x` to the
vector-Stieltjes integral for continuous BV paths and stopped-continuous `G`. -/
theorem tendsto_stratonovichSum_of_boundedVariationOn {x : ℝ → ℝ} {T t : ℝ} (ht : 0 ≤ t)
    (htT : t ≤ T) (hx_cont : ContinuousOn x (Icc 0 t)) (hx_bv : BoundedVariationOn x (Icc 0 t))
    {G : ℝ → (ℝ → ℝ) → ℝ} (hG : IsStoppedContinuous T G) {κ : Type*} {l : Filter κ}
    {M : κ → ℕ} {τ : ∀ k, Fin (M k + 1) → ℝ} (hτ_mono : ∀ k, Monotone (τ k))
    (hτ_zero : ∀ k, τ k 0 = 0) (hτ_last : ∀ k, τ k (Fin.last (M k)) = T)
    {δ : κ → ℝ} (hmesh : ∀ k (i : Fin (M k)), τ k i.succ - τ k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ stratonovichSum (fun s ↦ G s (stopPath s x)) x (stoppedPartition t (τ k))) l
      (𝓝 (∫ᵛ s in Ioc 0 t, G s (stopPath s x) ∂[ContinuousLinearMap.mul ℝ ℝ;
        hx_bv.vectorMeasureIcc ht])) :=
  tendsto_stratonovichSum_of_continuousOn_boundedVariationOn ht hx_cont hx_bv
    ((continuousOn_eval_stopped ht hx_cont (hG.comp_stopPath ⟨ht, htT⟩)).congr fun s hs ↦ by
      dsimp only; rw [stopPath_stopPath, min_eq_right hs.2])
    (fun k ↦ Monotone.stoppedPartition (hτ_mono k))
    (fun k ↦ by rw [stoppedPartition_zero (hτ_zero k ▸ ht), hτ_zero k])
    (fun k ↦ stoppedPartition_last (hτ_last k ▸ htT))
    (fun k i ↦ stoppedPartition_mesh_le (hτ_mono k) (hmesh k) i) hδ

/-- Evaluating a continuous function `h : E → G` at current time yields a stopped-continuous
functional `(t, x) ↦ h (x t)`. -/
theorem isStoppedContinuous_comp_eval {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]
    {T : ℝ} {h : E → G} (hh : Continuous h) : IsStoppedContinuous T (fun t x ↦ h (x t)) := by
  refine ⟨fun t ht x y _ _ heq ↦ congrArg h (heq ⟨ht.1, le_rfl⟩), fun t ht x hx ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp (hh.continuousAt (x := x t)) ε hε
  refine ⟨δ, hδ, fun t' ht' x' hx' hd ↦ ?_⟩
  rw [← dist_eq_norm, dist_comm]; refine hb ?_
  rw [dist_eq_norm, norm_sub_rev, ← stopPath_eq_of_le (le_max_left t t') x,
    ← stopPath_eq_of_le (le_max_right t t') x']
  exact ((norm_sub_le_supDistIcc (hx.stopPath t) (hx'.stopPath t')
    ⟨le_max_of_le_left ht.1, max_le ht.2 ht'.2⟩).trans
    (supDistIcc_stopPath_le_stoppedPathDist T t x t' x')).trans_lt hd

/-- Classical `C²(ℝ)` Stratonovich chain rule (`HasPathwiseStratonovichIntegral` form). -/
theorem hasPathwiseStratonovichIntegral_deriv_of_contDiff {x V : ℝ → ℝ} {T t : ℝ}
    {κ : Type*} {l : Filter κ} [l.NeBot] {M : κ → ℕ} {τ : ∀ k, Fin (M k + 1) → ℝ}
    (hX : HasFollmerQuadVar x V T t l τ) {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) :
    HasPathwiseStratonovichIntegral (fun s y ↦ deriv h (y s)) x t l τ (h (x t) - h (x 0)) := by
  have hint := (isDupireCClass_eval_pointwise T 1 2 hh).hasPathwiseStratonovichIntegral hX
  have h1 : unitVertDeriv (fun s (y : ℝ → ℝ) ↦ h (y s)) = fun s y ↦ deriv h (y s) := by
    ext s y
    rw [← iterDupireDeriv_nil T (fun u z ↦ h (z u)), ← iterDupireDeriv_true_cons,
      iterDupireDeriv_eval_pointwise]; simp [iteratedDeriv_one]
  have h0 : horizDeriv T (fun s (y : ℝ → ℝ) ↦ h (y s)) = 0 := by
    ext s y
    rw [← iterDupireDeriv_nil T (fun u z ↦ h (z u)), ← iterDupireDeriv_false_cons,
      iterDupireDeriv_eval_pointwise]; simp
  simpa [h1, h0, stopPath_eq_of_le le_rfl] using hint

/-- Classical `C²(ℝ)` Stratonovich chain rule (`stratonovichSum` form). -/
theorem tendsto_stratonovichSum_deriv_of_contDiff {x V : ℝ → ℝ} {T t : ℝ}
    {κ : Type*} {l : Filter κ} [l.NeBot] {M : κ → ℕ} {τ : ∀ k, Fin (M k + 1) → ℝ}
    (hX : HasFollmerQuadVar x V T t l τ) {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) :
    Tendsto (fun k ↦ stratonovichSum (deriv h ∘ x) x (stoppedPartition t (τ k))) l
      (𝓝 (h (x t) - h (x 0))) :=
  (hasPathwiseStratonovichIntegral_deriv_of_contDiff hX hh).congr fun k ↦
    stepStratonovichSum_eq_stratonovichSum_of_state (fun _ _ ↦ rfl) x
      (Monotone.stoppedPartition (hX.monotone_partition k))

end FunctionalStratonovichFormula

end ProbabilityTheory

end
