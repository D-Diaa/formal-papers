module

public import PaperLib.Statistics.HighDimensional.LocalEntropy.Basic

import Mathlib.Data.Sym.Card

/-!
# Local Metric Entropy of Euclidean and $\ell_1$ Constraint Balls

Explicit geometric properties, Maurey empirical covering bounds, signed coordinate basis packings,
and local metric entropy bounds for unconstrained Euclidean space, closed Euclidean balls, and
closed $\ell_1$ balls in `EuclideanSpace ℝ (Fin n)`. All results are proved under standard Lean
axioms.

## Main declarations

- `PaperLib.ProbabilityTheory.localPackingNumber_mono_set`,
  `PaperLib.ProbabilityTheory.localMetricEntropy_mono_set`,
  `PaperLib.ProbabilityTheory.not_isBounded_univ_euclidean`,
  `PaperLib.ProbabilityTheory.diam_closedBall_euclidean`,
  `PaperLib.ProbabilityTheory.localMetricEntropy_univ_bounds`,
  `PaperLib.ProbabilityTheory.localMetricEntropy_closedBall_bounds`.
- `PaperLib.ProbabilityTheory.l1ClosedBall`, `PaperLib.ProbabilityTheory.l1ClosedBall_def`,
  `PaperLib.ProbabilityTheory.mem_l1ClosedBall_iff`,
  `PaperLib.ProbabilityTheory.convex_l1ClosedBall`,
  `PaperLib.ProbabilityTheory.isStarShaped_l1ClosedBall`,
  `PaperLib.ProbabilityTheory.isClosed_l1ClosedBall`,
  `PaperLib.ProbabilityTheory.l1ClosedBall_subset_closedBall`,
  `PaperLib.ProbabilityTheory.closedBall_div_sqrt_subset_l1ClosedBall`,
  `PaperLib.ProbabilityTheory.isBounded_l1ClosedBall`,
  `PaperLib.ProbabilityTheory.diam_l1ClosedBall`.
- `PaperLib.ProbabilityTheory.exists_finset_cover_l1ClosedBall`,
  `PaperLib.ProbabilityTheory.localPackingNumber_l1ClosedBall_le_choose_of_lt`,
  `PaperLib.ProbabilityTheory.localPackingNumber_l1ClosedBall_le_choose`,
  `PaperLib.ProbabilityTheory.localMetricEntropy_l1ClosedBall_le_of_le_div_sqrt`,
  `PaperLib.ProbabilityTheory.le_localMetricEntropy_l1ClosedBall_of_le_div_sqrt`,
  `PaperLib.ProbabilityTheory.localMetricEntropy_l1ClosedBall_bounds_of_le_div_sqrt`,
  `PaperLib.ProbabilityTheory.localMetricEntropy_l1ClosedBall_le_of_div_sqrt_lt`.
- `PaperLib.ProbabilityTheory.two_mul_le_localPackingNumber_l1ClosedBall`,
  `PaperLib.ProbabilityTheory.log_two_mul_le_localMetricEntropy_l1ClosedBall`,
  `PaperLib.ProbabilityTheory.l1ClosedBall_ssubset_closedBall_fin_two`,
  `PaperLib.ProbabilityTheory.localMetricEntropy_l1ClosedBall_fin_two_bounds`.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Monotonicity, Unconstrained Space, and Euclidean $\ell_2$ Balls -/

section EuclideanBalls

/-- `localPackingNumber` is monotone with respect to set inclusion. -/
theorem localPackingNumber_mono_set {E : Type*} [PseudoMetricSpace E] {K₁ K₂ : Set E}
    (hsub : K₁ ⊆ K₂) (r c : ℝ) :
    localPackingNumber K₁ r c ≤ localPackingNumber K₂ r c := by
  rw [localPackingNumber_def]
  refine iSup₂_le fun ν hν ↦ ?_
  have hinter : K₁ ∩ Metric.closedBall ν r ⊆ K₂ ∩ Metric.closedBall ν r :=
    inter_subset_inter_left _ hsub
  exact (closedPackingNumber_mono_set hinter).trans
    (closedPackingNumber_inter_closedBall_le_localPackingNumber (hsub hν) r c)

/-- In `EuclideanSpace ℝ (Fin n)`, `localMetricEntropy` is monotone with respect to set
inclusion. -/
theorem localMetricEntropy_mono_set {n : ℕ} {K₁ K₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hsub : K₁ ⊆ K₂) (r c : ℝ) :
    localMetricEntropy K₁ r c ≤ localMetricEntropy K₂ r c := by
  rcases K₁.eq_empty_or_nonempty with rfl | hne₁
  · rw [localMetricEntropy_empty]
    exact localMetricEntropy_nonneg K₂ r c
  · rcases le_or_gt r 0 with hr | hr
    · simp [localMetricEntropy_of_nonpos hr]
    · by_cases hc : 1 < c
      · have hc0 : 0 < c := zero_lt_one.trans hc
        have hfin₁ := localPackingNumber_ne_top K₁ hr hc0
        have hfin₂ := localPackingNumber_ne_top K₂ hr hc0
        rw [localMetricEntropy_eq_log hne₁ hr hc hfin₁,
          localMetricEntropy_eq_log (hne₁.mono hsub) hr hc hfin₂]
        have hpos₁ : 0 < ((localPackingNumber K₁ r c).toNat : ℝ) := by
          have h1 : (1 : ℕ∞) ≤ ((localPackingNumber K₁ r c).toNat : ℕ∞) := by
            rw [ENat.natCast_toNat hfin₁]
            exact one_le_localPackingNumber hne₁ hr.le c
          exact_mod_cast lt_of_lt_of_le zero_lt_one (Nat.cast_le (α := ℕ∞).mp h1)
        have hle : ((localPackingNumber K₁ r c).toNat : ℝ) ≤
            ((localPackingNumber K₂ r c).toNat : ℝ) := by
          exact_mod_cast ENat.toNat_le_toNat (localPackingNumber_mono_set hsub r c) hfin₂
        exact Real.log_le_log hpos₁ hle
      · classical
        rw [localMetricEntropy_def K₁, localMetricEntropy_def K₂]
        simp [hc]

/-- For `1 ≤ n`, the full ambient space `Set.univ : Set (EuclideanSpace ℝ (Fin n))` is unbounded. -/
theorem not_isBounded_univ_euclidean {n : ℕ} (hn : 1 ≤ n) :
    ¬ Bornology.IsBounded (Set.univ : Set (EuclideanSpace ℝ (Fin n))) := by
  intro hb
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hb
  let i₀ : Fin n := ⟨0, hn⟩
  let v : EuclideanSpace ℝ (Fin n) := (max R 0 + 1) • PiLp.single 2 i₀ (1 : ℝ)
  have hv : v ∈ Metric.closedBall 0 R := hR (mem_univ v)
  rw [mem_closedBall_zero_iff] at hv
  have hnorm : ‖v‖ = max R 0 + 1 := by
    have hpos : 0 ≤ max R 0 + 1 := by positivity
    simp [v, norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos]
  linarith [le_max_left R 0]

/-- For `1 ≤ n` and `0 ≤ R`, the diameter of any closed Euclidean ball `Metric.closedBall x R` in
`EuclideanSpace ℝ (Fin n)` equals `2 * R`. -/
theorem diam_closedBall_euclidean {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : 0 ≤ R) :
    Metric.diam (Metric.closedBall x R) = 2 * R := by
  refine le_antisymm (Metric.diam_closedBall hR) ?_
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := PiLp.single 2 i₀ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let y : EuclideanSpace ℝ (Fin n) := x + R • e₀
  let z : EuclideanSpace ℝ (Fin n) := x - R • e₀
  have hy : y ∈ Metric.closedBall x R := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hR, he₀, mul_one]
  have hz : z ∈ Metric.closedBall x R := by
    have hzx : z - x = -(R • e₀) := by simp only [z]; module
    rw [mem_closedBall, dist_eq_norm, hzx, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hR, he₀, mul_one]
  have hdist : dist y z = 2 * R := by
    have hsub : y - z = (2 * R) • e₀ := by
      simp only [y, z]
      module
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), he₀,
      mul_one]
  rw [← hdist]
  exact Metric.dist_le_diam_of_mem Metric.isBounded_closedBall hy hz

/-- Two-sided local metric entropy bounds for the unconstrained space
`Set.univ : Set (EuclideanSpace ℝ (Fin n))` for all `0 < r` and `1 < c` (including `n = 0`). -/
theorem localMetricEntropy_univ_bounds (n : ℕ) {r c : ℝ} (hr : 0 < r) (hc : 1 < c) :
    (n : ℝ) * Real.log c ≤ localMetricEntropy (Set.univ : Set (EuclideanSpace ℝ (Fin n))) r c ∧
      localMetricEntropy (Set.univ : Set (EuclideanSpace ℝ (Fin n))) r c ≤
        (n : ℝ) * Real.log (1 + 2 * c) :=
  ⟨mul_log_le_localMetricEntropy_of_closedBall_subset (ν := 0) hr hc (subset_univ _),
    localMetricEntropy_le_mul_log Set.univ r (by linarith)⟩

/-- Two-sided local metric entropy bounds for a closed Euclidean ball `Metric.closedBall x R` in
`EuclideanSpace ℝ (Fin n)` for `0 < r ≤ R` and `1 < c` (including `n = 0`). -/
theorem localMetricEntropy_closedBall_bounds {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {R r c : ℝ} (hr0 : 0 < r) (hrR : r ≤ R) (hc : 1 < c) :
    (n : ℝ) * Real.log c ≤ localMetricEntropy (Metric.closedBall x R) r c ∧
      localMetricEntropy (Metric.closedBall x R) r c ≤ (n : ℝ) * Real.log (1 + 2 * c) :=
  ⟨mul_log_le_localMetricEntropy_of_closedBall_subset hr0 hc (Metric.closedBall_subset_closedBall
    hrR), localMetricEntropy_le_mul_log (Metric.closedBall x R) r (by linarith)⟩

end EuclideanBalls

/-! ### 2. The $\ell_1$ Closed Ball and Maurey Empirical Covering -/

section L1Ball

/-- The closed $\ell_1$ ball `{x ∈ ℝ^n | ∑ i, ‖x i‖ ≤ R}` in `EuclideanSpace ℝ (Fin n)`. -/
def l1ClosedBall (n : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∑ i : Fin n, ‖x i‖ ≤ R}

/-- Definitional expansion of `PaperLib.ProbabilityTheory.l1ClosedBall`. -/
theorem l1ClosedBall_def (n : ℕ) (R : ℝ) :
    l1ClosedBall n R = {x : EuclideanSpace ℝ (Fin n) | ∑ i : Fin n, ‖x i‖ ≤ R} := by rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.l1ClosedBall`. -/
@[simp, grind =]
theorem mem_l1ClosedBall_iff {n : ℕ} {R : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ l1ClosedBall n R ↔ ∑ i : Fin n, ‖x i‖ ≤ R := by rfl

/-- The $\ell_1$ ball `l1ClosedBall n R` is convex. -/
theorem convex_l1ClosedBall (n : ℕ) (R : ℝ) : Convex ℝ (l1ClosedBall n R) := by
  intro x hx y hy a b ha hb hab
  rw [mem_l1ClosedBall_iff] at hx hy ⊢
  calc ∑ i : Fin n, ‖(a • x + b • y) i‖
      ≤ ∑ i : Fin n, (a * ‖x i‖ + b * ‖y i‖) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        calc ‖a • x i + b • y i‖
            ≤ ‖a • x i‖ + ‖b • y i‖ := norm_add_le _ _
          _ = a * ‖x i‖ + b * ‖y i‖ := by
              simp [Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
    _ = a * (∑ i : Fin n, ‖x i‖) + b * (∑ i : Fin n, ‖y i‖) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ a * R + b * R := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    _ = (a + b) * R := by ring
    _ = R := by rw [hab, one_mul]

/-- For `0 ≤ R`, `l1ClosedBall n R` is star-shaped (with center `0`). -/
theorem isStarShaped_l1ClosedBall (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    IsStarShaped (l1ClosedBall n R) :=
  IsStarShaped.of_convex (convex_l1ClosedBall n R) ⟨0, by simp [hR]⟩

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous fun x ↦ ∑ i ∈ s, f i x :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    exact hfa.add hfs

/-- `l1ClosedBall n R` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_l1ClosedBall (n : ℕ) (R : ℝ) : IsClosed (l1ClosedBall n R) := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, ‖x i‖ :=
    continuous_sum_finset Finset.univ
      fun i _ ↦ (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).norm
  exact isClosed_Iic.preimage hcont

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hfs
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hih := ih hfs
    nlinarith

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexpand : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * (s.card : ℝ) * (∑ i ∈ s, f i ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℝ) * f i ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, f j ^ 2 := by
      intro i _
      calc ∑ j ∈ s, (f i - f j) ^ 2
          = ∑ j ∈ s, (f i ^ 2 - 2 * f i * f j + f j ^ 2) :=
            Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ _ ∈ s, f i ^ 2) - (∑ j ∈ s, 2 * f i * f j) + ∑ j ∈ s, f j ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (s.card : ℝ) * f i ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, f j ^ 2 := by
            simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

/-- Every vector in `l1ClosedBall n R` lies in the Euclidean closed ball `Metric.closedBall 0 R`
(since `‖x‖_2 ≤ ‖x‖_1`). -/
theorem l1ClosedBall_subset_closedBall (n : ℕ) (R : ℝ) :
    l1ClosedBall n R ⊆ Metric.closedBall 0 R := by
  intro x hx
  rw [mem_l1ClosedBall_iff] at hx
  rw [mem_closedBall_zero_iff]
  have h0 : 0 ≤ ∑ i : Fin n, ‖x i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hR : 0 ≤ R := h0.trans hx
  have hsq : ‖x‖ ^ 2 ≤ R ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact (sum_sq_le_sq_sum_of_nonneg Finset.univ fun _ _ ↦ norm_nonneg _).trans
      (pow_le_pow_left₀ h0 hx 2)
  nlinarith [norm_nonneg x]

/-- For `0 ≤ R`, the scaled Euclidean ball `Metric.closedBall 0 (R / √n)` is contained in
`l1ClosedBall n R` (by Cauchy–Schwarz `‖x‖_1 ≤ √n * ‖x‖_2`, and trivially at `n = 0`). -/
theorem closedBall_div_sqrt_subset_l1ClosedBall (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    Metric.closedBall 0 (R / Real.sqrt n) ⊆ l1ClosedBall n R := by
  intro x hx
  rw [mem_closedBall_zero_iff] at hx
  rw [mem_l1ClosedBall_iff]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hR]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hcs : (∑ i : Fin n, ‖x i‖) ^ 2 ≤ (n : ℝ) * ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simpa using sq_sum_le_card_mul_sum_sq Finset.univ (fun i : Fin n ↦ ‖x i‖)
    have hnorm_sq : ‖x‖ ^ 2 ≤ (R / Real.sqrt n) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg x) hx 2
    have hsq : (∑ i : Fin n, ‖x i‖) ^ 2 ≤ R ^ 2 := by
      calc (∑ i : Fin n, ‖x i‖) ^ 2
          ≤ (n : ℝ) * (R / Real.sqrt n) ^ 2 :=
            hcs.trans (mul_le_mul_of_nonneg_left hnorm_sq hn_pos.le)
        _ = (n : ℝ) * (R ^ 2 / (Real.sqrt n) ^ 2) := by rw [div_pow]
        _ = R ^ 2 := by
            rw [Real.sq_sqrt hn_pos.le, mul_div_cancel₀ _ hn_pos.ne']
    have hsum_nonneg : 0 ≤ ∑ i : Fin n, ‖x i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    nlinarith

/-- `l1ClosedBall n R` is bounded in `EuclideanSpace ℝ (Fin n)`. -/
theorem isBounded_l1ClosedBall (n : ℕ) (R : ℝ) :
    Bornology.IsBounded (l1ClosedBall n R) :=
  Metric.isBounded_closedBall.subset (l1ClosedBall_subset_closedBall n R)

/-- For `1 ≤ n` and `0 ≤ R`, the Euclidean diameter of `l1ClosedBall n R` is `2 * R`. -/
theorem diam_l1ClosedBall {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R) :
    Metric.diam (l1ClosedBall n R) = 2 * R := by
  refine le_antisymm ?_ ?_
  · exact (Metric.diam_mono (l1ClosedBall_subset_closedBall n R)
      Metric.isBounded_closedBall).trans (Metric.diam_closedBall hR)
  · let i₀ : Fin n := ⟨0, hn⟩
    let e₀ : EuclideanSpace ℝ (Fin n) := PiLp.single 2 i₀ (1 : ℝ)
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    let y : EuclideanSpace ℝ (Fin n) := R • e₀
    let z : EuclideanSpace ℝ (Fin n) := -(R • e₀)
    have hy : y ∈ l1ClosedBall n R := by
      rw [mem_l1ClosedBall_iff, Finset.sum_eq_single i₀]
      · simp [y, e₀, abs_of_nonneg hR]
      · intro j _ hj
        simp [y, e₀, hj]
      · simp
    have hz : z ∈ l1ClosedBall n R := by
      rw [mem_l1ClosedBall_iff, Finset.sum_eq_single i₀]
      · simp [z, e₀, abs_of_nonneg hR]
      · intro j _ hj
        simp [z, e₀, hj]
      · simp
    have hdist : dist y z = 2 * R := by
      have hsub : y - z = (2 * R) • e₀ := by simp only [y, z]; module
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        he₀_norm, mul_one]
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem (isBounded_l1ClosedBall n R) hy hz

private def maureyAtom (n : ℕ) (R : ℝ) : Option (Bool × Fin n) → EuclideanSpace ℝ (Fin n)
  | none => 0
  | some (true, i) => R • PiLp.single 2 i (1 : ℝ)
  | some (false, i) => -(R • PiLp.single 2 i (1 : ℝ))

private def maureyWeight {n : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Option (Bool × Fin n) → ℝ
  | none => 1 - (∑ i : Fin n, |x i|) / R
  | some (true, i) => max (x i) 0 / R
  | some (false, i) => max (-x i) 0 / R

private lemma maureyAtom_norm_le {n : ℕ} {R : ℝ} (hR : 0 ≤ R) (a : Option (Bool × Fin n)) :
    ‖maureyAtom n R a‖ ≤ R := by
  cases a with
  | none => simp [maureyAtom, hR]
  | some p =>
    rcases p with ⟨b, i⟩
    cases b <;> simp [maureyAtom, norm_smul, Real.norm_eq_abs, abs_of_nonneg hR]

private lemma maureyWeight_nonneg {n : ℕ} {R : ℝ} (hR : 0 < R) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ l1ClosedBall n R) (a : Option (Bool × Fin n)) :
    0 ≤ maureyWeight R x a := by
  cases a with
  | none =>
    simp only [maureyWeight, sub_nonneg]
    rw [div_le_one hR]
    simpa [Real.norm_eq_abs] using hx
  | some p =>
    rcases p with ⟨b, i⟩
    cases b <;> simp only [maureyWeight] <;> positivity

private lemma sum_maureyWeight {n : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ a : Option (Bool × Fin n), maureyWeight R x a = 1 := by
  have hmax : ∀ t : ℝ, max t 0 + max (-t) 0 = |t| := fun t ↦ by
    rcases le_or_gt 0 t with ht | ht
    · rw [max_eq_left ht, max_eq_right (by linarith), abs_of_nonneg ht, add_zero]
    · rw [max_eq_right ht.le, max_eq_left (by linarith), abs_of_neg ht, zero_add]
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  have hbool : ∀ b_sum : Fin n,
      (∑ b : Bool, maureyWeight R x (some (b, b_sum))) = |x b_sum| / R := by
    intro i
    rw [Fintype.sum_bool]
    simp only [maureyWeight]
    rw [← add_div, hmax]
  rw [Fintype.sum_congr _ _ fun b ↦ rfl]
  calc maureyWeight R x none + ∑ b : Bool, ∑ i : Fin n, maureyWeight R x (some (b, i))
      = (1 - (∑ i : Fin n, |x i|) / R) +
          ∑ i : Fin n, ∑ b : Bool, maureyWeight R x (some (b, i)) := by
        rw [Finset.sum_comm]; rfl
    _ = (1 - (∑ i : Fin n, |x i|) / R) + ∑ i : Fin n, |x i| / R := by
        simp only [hbool]
    _ = 1 := by rw [← Finset.sum_div]; ring

private lemma sum_maureyWeight_mul_coord {n : ℕ} {R : ℝ} (hR : 0 < R)
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    ∑ a : Option (Bool × Fin n), maureyWeight R x a * (maureyAtom n R a k) = x k := by
  have hdiff : ∀ t : ℝ, max t 0 - max (-t) 0 = t := fun t ↦ by
    rcases le_or_gt 0 t with ht | ht
    · rw [max_eq_left ht, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right ht.le, max_eq_left (by linarith), zero_sub, neg_neg]
  rw [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [maureyAtom, maureyWeight, PiLp.zero_apply, mul_zero, zero_add, PiLp.smul_apply,
    PiLp.neg_apply, PiLp.single_apply, smul_eq_mul]
  have htrue : ∑ i : Fin n, max (x i) 0 / R * (R * if k = i then 1 else 0) = max (x k) 0 := by
    rw [Finset.sum_eq_single k]
    · simp [div_mul_cancel₀ _ hR.ne']
    · intro i _ hik
      simp [Ne.symm hik]
    · simp
  have hfalse : ∑ i : Fin n, max (-x i) 0 / R * -(R * if k = i then 1 else 0) =
      -max (-x k) 0 := by
    rw [Finset.sum_eq_single k]
    · simp [div_mul_cancel₀ _ hR.ne']
    · intro i _ hik
      simp [Ne.symm hik]
    · simp
  rw [htrue, hfalse, ← sub_eq_add_neg, hdiff]

private lemma sum_prod_maurey_variance {α : Type*} [Fintype α] {m : ℕ} (w g : α → ℝ)
    (hw1 : ∑ a : α, w a = 1) (hwg : ∑ a : α, w a * g a = 0) :
    ∑ f : Fin m → α, (∏ j : Fin m, w (f j)) * (∑ j : Fin m, g (f j)) ^ 2 =
      (m : ℝ) * ∑ a : α, w a * g a ^ 2 := by
  have hexp : ∀ f : Fin m → α,
      (∏ j : Fin m, w (f j)) * (∑ j : Fin m, g (f j)) ^ 2 =
        ∑ j₁ : Fin m, ∑ j₂ : Fin m, (∏ j : Fin m, w (f j)) * (g (f j₁) * g (f j₂)) := by
    intro f
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hcomm2 : ∑ j₁ : Fin m, ∑ f : Fin m → α, ∑ j₂ : Fin m,
      (∏ j : Fin m, w (f j)) * (g (f j₁) * g (f j₂)) =
      ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ f : Fin m → α,
        (∏ j : Fin m, w (f j)) * (g (f j₁) * g (f j₂)) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hcomm2]
  have hpair : ∀ j₁ j₂ : Fin m,
      (∑ f : Fin m → α, (∏ j : Fin m, w (f j)) * (g (f j₁) * g (f j₂))) =
        if j₁ = j₂ then ∑ a : α, w a * g a ^ 2 else 0 := by
    intro j₁ j₂
    split_ifs with hjj
    · subst hjj
      let H : Fin m → α → ℝ := fun j a ↦ if j = j₁ then w a * g a ^ 2 else w a
      have hHprod : ∀ f : Fin m → α,
          ∏ j : Fin m, H j (f j) = (∏ j : Fin m, w (f j)) * (g (f j₁) * g (f j₁)) := by
        intro f
        have hsplit : ∏ j : Fin m, H j (f j) =
            ∏ j : Fin m, (w (f j) * if j = j₁ then g (f j) ^ 2 else 1) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          dsimp only [H]
          split_ifs <;> ring
        rw [hsplit, Finset.prod_mul_distrib, Fintype.prod_ite_eq']
        ring
      simp_rw [← hHprod, ← Fintype.prod_sum]
      rw [Finset.prod_eq_single j₁]
      · simp [H]
      · intro j _ hj
        simp [H, hj, hw1]
      · simp
    · let H : Fin m → α → ℝ := fun j a ↦
        if j = j₁ then w a * g a else if j = j₂ then w a * g a else w a
      have hHprod : ∀ f : Fin m → α,
          ∏ j : Fin m, H j (f j) = (∏ j : Fin m, w (f j)) * (g (f j₁) * g (f j₂)) := by
        intro f
        have hsplit : ∏ j : Fin m, H j (f j) =
            (∏ j : Fin m, w (f j)) *
              (∏ j : Fin m, if j = j₁ then g (f j) else 1) *
              (∏ j : Fin m, if j = j₂ then g (f j) else 1) := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          dsimp only [H]
          by_cases h1 : j = j₁
          · subst h1; simp [hjj]
          · by_cases h2 : j = j₂
            · subst h2; simp [h1]
            · simp [h1, h2]
        rw [hsplit, Fintype.prod_ite_eq', Fintype.prod_ite_eq', mul_assoc]
      simp_rw [← hHprod, ← Fintype.prod_sum]
      refine Finset.prod_eq_zero (Finset.mem_univ j₁) ?_
      simp [H, hwg]
  simp_rw [hpair]
  simp

/-- **Maurey empirical covering bound**: for `0 < R` and `0 < δ`, setting `m := ⌈R ^ 2 / δ ^ 2⌉₊`,
there exists a finite external `δ`-cover `C` of `l1ClosedBall n R` of cardinality at most
`(2 * n + m).choose m`, formed by `m`-fold averages of `{0, ± R e_i}`. -/
theorem exists_finset_cover_l1ClosedBall (n : ℕ) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin n)),
      C.card ≤ (2 * n + ⌈R ^ 2 / δ ^ 2⌉₊).choose ⌈R ^ 2 / δ ^ 2⌉₊ ∧
        l1ClosedBall n R ⊆ ⋃ z ∈ C, Metric.closedBall z δ := by
  classical
  let m : ℕ := ⌈R ^ 2 / δ ^ 2⌉₊
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (div_pos (sq_pos_of_pos hR) (sq_pos_of_pos hδ))
  have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hR_le_m : R ^ 2 / (m : ℝ) ≤ δ ^ 2 := by
    have hceil : R ^ 2 / δ ^ 2 ≤ (m : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hm_real_pos]
    have h1 := (div_le_iff₀ (sq_pos_of_pos hδ)).mp hceil
    linarith
  let α := Option (Bool × Fin n)
  let avg : Sym α m → EuclideanSpace ℝ (Fin n) :=
    fun s ↦ (m : ℝ)⁻¹ • ((s : Multiset α).map (maureyAtom n R)).sum
  let C : Finset (EuclideanSpace ℝ (Fin n)) := Finset.univ.image avg
  refine ⟨C, ?_, ?_⟩
  · have hcardα : Fintype.card α = 2 * n + 1 := by
      simp [α, Fintype.card_option, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    calc C.card
        ≤ (Finset.univ : Finset (Sym α m)).card := Finset.card_image_le
      _ = Fintype.card (Sym α m) := Finset.card_univ
      _ = (Fintype.card α + m - 1).choose m := Sym.card_sym_eq_choose m
      _ = (2 * n + m).choose m := by rw [hcardα]; congr 1; omega
  · intro x hx
    let w : α → ℝ := maureyWeight R x
    have hw_nonneg : ∀ a : α, 0 ≤ w a := maureyWeight_nonneg hR hx
    have hw_sum : ∑ a : α, w a = 1 := sum_maureyWeight R x
    have hprod_sum : ∑ f : Fin m → α, ∏ j : Fin m, w (f j) = 1 := by
      have h := Fintype.prod_sum (fun (_ : Fin m) (a : α) ↦ w a)
      rw [← h]
      simp [hw_sum]
    let emp : (Fin m → α) → EuclideanSpace ℝ (Fin n) :=
      fun f ↦ (m : ℝ)⁻¹ • ∑ j : Fin m, maureyAtom n R (f j)
    have hexp_le : ∑ f : Fin m → α, (∏ j : Fin m, w (f j)) * ‖emp f - x‖ ^ 2 ≤ δ ^ 2 := by
      have hnorm_emp : ∀ f : Fin m → α,
          ‖emp f - x‖ ^ 2 =
            (m : ℝ)⁻¹ ^ 2 * ∑ k : Fin n, (∑ j : Fin m, (maureyAtom n R (f j) k - x k)) ^ 2 := by
        intro f
        rw [PiLp.norm_sq_eq_of_L2]
        have hcoord : ∀ k : Fin n,
            ‖(emp f - x) k‖ ^ 2 =
              (m : ℝ)⁻¹ ^ 2 * (∑ j : Fin m, (maureyAtom n R (f j) k - x k)) ^ 2 := by
          intro k
          have hk : (emp f - x) k =
              (m : ℝ)⁻¹ * ∑ j : Fin m, (maureyAtom n R (f j) k - x k) := by
            simp only [emp, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            have hsum_apply : (∑ j : Fin m, maureyAtom n R (f j)) k =
                ∑ j : Fin m, maureyAtom n R (f j) k := by
              change WithLp.ofLp (∑ j : Fin m, maureyAtom n R (f j)) k = _
              simp
            rw [hsum_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
              nsmul_eq_mul]
            field_simp [hm_real_pos.ne']
          rw [Real.norm_eq_abs, sq_abs, hk, mul_pow]
        simp_rw [hcoord, ← Finset.mul_sum]
      simp_rw [hnorm_emp]
      have hswap : ∑ f : Fin m → α,
          (∏ j : Fin m, w (f j)) *
            ((m : ℝ)⁻¹ ^ 2 * ∑ k : Fin n, (∑ j : Fin m, (maureyAtom n R (f j) k - x k)) ^ 2) =
          (m : ℝ)⁻¹ ^ 2 * ∑ k : Fin n,
            ∑ f : Fin m → α, (∏ j : Fin m, w (f j)) *
              (∑ j : Fin m, (maureyAtom n R (f j) k - x k)) ^ 2 := by
        have hinner : ∀ f : Fin m → α,
            (∏ j : Fin m, w (f j)) *
              ((m : ℝ)⁻¹ ^ 2 * ∑ k : Fin n,
                (∑ j : Fin m, (maureyAtom n R (f j) k - x k)) ^ 2) =
            (m : ℝ)⁻¹ ^ 2 * ∑ k : Fin n, (∏ j : Fin m, w (f j)) *
              (∑ j : Fin m, (maureyAtom n R (f j) k - x k)) ^ 2 := by
          intro f
          rw [← mul_assoc, mul_comm _ ((m : ℝ)⁻¹ ^ 2), mul_assoc, Finset.mul_sum]
        rw [Finset.sum_congr rfl fun f _ ↦ hinner f, ← Finset.mul_sum, Finset.sum_comm]
      rw [hswap]
      have hcoord_var : ∀ k : Fin n,
          ∑ f : Fin m → α, (∏ j : Fin m, w (f j)) *
            (∑ j : Fin m, (maureyAtom n R (f j) k - x k)) ^ 2 =
          (m : ℝ) * ∑ a : α, w a * (maureyAtom n R a k - x k) ^ 2 := by
        intro k
        refine sum_prod_maurey_variance w (fun a ↦ maureyAtom n R a k - x k) hw_sum ?_
        have h1 : ∀ a : α, w a * (maureyAtom n R a k - x k) =
            w a * maureyAtom n R a k - x k * w a := fun a ↦ by ring
        simp_rw [h1]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
          sum_maureyWeight_mul_coord hR x k, hw_sum, mul_one, sub_self]
      simp_rw [hcoord_var, ← Finset.mul_sum]
      have hsum_atom : ∑ k : Fin n, ∑ a : α, w a * (maureyAtom n R a k - x k) ^ 2 ≤ R ^ 2 := by
        have hle_k : ∀ k : Fin n,
            ∑ a : α, w a * (maureyAtom n R a k - x k) ^ 2 ≤
              ∑ a : α, w a * (maureyAtom n R a k) ^ 2 := by
          intro k
          have hexp_k : ∀ a : α, w a * (maureyAtom n R a k - x k) ^ 2 =
              w a * (maureyAtom n R a k) ^ 2 - 2 * x k * (w a * maureyAtom n R a k) +
                x k ^ 2 * w a := fun a ↦ by ring
          simp_rw [hexp_k]
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            sum_maureyWeight_mul_coord hR x k, hw_sum]
          nlinarith [sq_nonneg (x k)]
        calc ∑ k : Fin n, ∑ a : α, w a * (maureyAtom n R a k - x k) ^ 2
            ≤ ∑ k : Fin n, ∑ a : α, w a * (maureyAtom n R a k) ^ 2 :=
              Finset.sum_le_sum fun k _ ↦ hle_k k
          _ = ∑ a : α, w a * ∑ k : Fin n, (maureyAtom n R a k) ^ 2 := by
              rw [Finset.sum_comm]
              simp_rw [← Finset.mul_sum]
          _ = ∑ a : α, w a * ‖maureyAtom n R a‖ ^ 2 := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [PiLp.norm_sq_eq_of_L2]
              simp [Real.norm_eq_abs, sq_abs]
          _ ≤ ∑ a : α, w a * R ^ 2 := by
              refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (hw_nonneg a)
              exact pow_le_pow_left₀ (norm_nonneg _) (maureyAtom_norm_le hR.le a) 2
          _ = R ^ 2 := by rw [← Finset.sum_mul, hw_sum, one_mul]
      calc (m : ℝ)⁻¹ ^ 2 * ((m : ℝ) * ∑ k : Fin n, ∑ a : α, w a * (maureyAtom n R a k - x k) ^ 2)
          ≤ (m : ℝ)⁻¹ ^ 2 * ((m : ℝ) * R ^ 2) := by gcongr
        _ = R ^ 2 / (m : ℝ) := by field_simp [hm_real_pos.ne']
        _ ≤ δ ^ 2 := hR_le_m
    have hexists_f : ∃ f : Fin m → α, ‖emp f - x‖ ^ 2 ≤ δ ^ 2 := by
      by_contra! hgt
      have hprod_nonneg : ∀ f : Fin m → α, 0 ≤ ∏ j : Fin m, w (f j) :=
        fun f ↦ Finset.prod_nonneg fun j _ ↦ hw_nonneg (f j)
      have hexists_pos : ∃ f₀ : Fin m → α, 0 < ∏ j : Fin m, w (f₀ j) := by
        by_contra! hzero
        have h0 : ∑ f : Fin m → α, ∏ j : Fin m, w (f j) ≤ 0 :=
          Finset.sum_nonpos fun f _ ↦ hzero f
        linarith
      obtain ⟨f₀, hf₀⟩ := hexists_pos
      have hstrict : ∑ f : Fin m → α, (∏ j : Fin m, w (f j)) * δ ^ 2 <
          ∑ f : Fin m → α, (∏ j : Fin m, w (f j)) * ‖emp f - x‖ ^ 2 := by
        refine Finset.sum_lt_sum (fun f _ ↦ mul_le_mul_of_nonneg_left (hgt f).le (hprod_nonneg f))
          ⟨f₀, Finset.mem_univ f₀, mul_lt_mul_of_pos_left (hgt f₀) hf₀⟩
      rw [← Finset.sum_mul, hprod_sum, one_mul] at hstrict
      linarith
    obtain ⟨f, hf⟩ := hexists_f
    let s : Sym α m := ⟨Finset.univ.val.map f, by simp⟩
    have hs_coe : (s : Multiset α) = Finset.univ.val.map f := rfl
    have havg_eq : avg s = emp f := by
      dsimp only [avg, emp]
      rw [hs_coe, Multiset.map_map]
      rfl
    simp only [mem_iUnion, exists_prop]
    refine ⟨avg s, Finset.mem_image_of_mem avg (Finset.mem_univ s), ?_⟩
    rw [mem_closedBall, dist_comm, dist_eq_norm, havg_eq]
    nlinarith [norm_nonneg (emp f - x)]

/-- Maurey local packing bound at arbitrary external cover resolution `δ` satisfying
`0 < δ` and `2 * δ < r / c`. -/
theorem localPackingNumber_l1ClosedBall_le_choose_of_lt (n : ℕ) {R r c δ : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hδr : 2 * δ < r / c) :
    localPackingNumber (l1ClosedBall n R) r c ≤
      ((2 * n + ⌈R ^ 2 / δ ^ 2⌉₊).choose ⌈R ^ 2 / δ ^ 2⌉₊ : ℕ∞) := by
  obtain ⟨C, hcard, hcov⟩ := exists_finset_cover_l1ClosedBall n hR hδ
  rw [localPackingNumber_def]
  refine iSup₂_le fun ν _ ↦ ?_
  have hcov' : l1ClosedBall n R ∩ Metric.closedBall ν r ⊆ ⋃ z ∈ C, Metric.closedBall z δ :=
    inter_subset_left.trans hcov
  exact (closedPackingNumber_le_card_of_subset_biUnion_closedBall hcov' hδr).trans
    (Nat.cast_le.mpr hcard)

/-- Maurey local packing bound for `l1ClosedBall n R` at `δ = r / (3 * c)`
(`m = ⌈9 * c ^ 2 * R ^ 2 / r ^ 2⌉₊`). -/
theorem localPackingNumber_l1ClosedBall_le_choose (n : ℕ) {R r c : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hc : 0 < c) :
    localPackingNumber (l1ClosedBall n R) r c ≤
      ((2 * n + ⌈9 * c ^ 2 * R ^ 2 / r ^ 2⌉₊).choose ⌈9 * c ^ 2 * R ^ 2 / r ^ 2⌉₊ : ℕ∞) := by
  have hδ : 0 < r / (3 * c) := by positivity
  have hδr : 2 * (r / (3 * c)) < r / c := by
    have hrc : 0 < r / c := div_pos hr hc
    linarith [show 2 * (r / (3 * c)) = (2 / 3 : ℝ) * (r / c) by ring]
  have heq : R ^ 2 / (r / (3 * c)) ^ 2 = 9 * c ^ 2 * R ^ 2 / r ^ 2 := by
    field_simp [hr.ne', hc.ne']
    ring
  simpa only [heq] using localPackingNumber_l1ClosedBall_le_choose_of_lt n hR hδ hδr

/-- Upper bound on the local metric entropy of `l1ClosedBall n R` in the small-radius regime
(valid unconditionally for all `r : ℝ` and `0 ≤ c`). -/
theorem localMetricEntropy_l1ClosedBall_le_of_le_div_sqrt (n : ℕ) (R r : ℝ) {c : ℝ}
    (hc : 0 ≤ c) :
    localMetricEntropy (l1ClosedBall n R) r c ≤ (n : ℝ) * Real.log (1 + 2 * c) :=
  localMetricEntropy_le_mul_log (l1ClosedBall n R) r hc

/-- Lower bound on the local metric entropy of `l1ClosedBall n R` in the regime
`0 < r ≤ R / √n` and `1 < c`. -/
theorem le_localMetricEntropy_l1ClosedBall_of_le_div_sqrt {n : ℕ} {R r c : ℝ}
    (hr0 : 0 < r) (hrR : r ≤ R / Real.sqrt n) (hc : 1 < c) :
    (n : ℝ) * Real.log c ≤ localMetricEntropy (l1ClosedBall n R) r c := by
  have hR : 0 ≤ R := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hrR; linarith
    · have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      have h1 : 0 < R / Real.sqrt n := hr0.trans_le hrR
      exact ((div_pos_iff_of_pos_right hsqrt).mp h1).le
  exact mul_log_le_localMetricEntropy_of_closedBall_subset hr0 hc
    ((Metric.closedBall_subset_closedBall hrR).trans
      (closedBall_div_sqrt_subset_l1ClosedBall n hR))

/-- Two-sided local metric entropy bounds for `l1ClosedBall n R` in the small-radius regime
`0 < r ≤ R / √n` and `1 < c`. -/
theorem localMetricEntropy_l1ClosedBall_bounds_of_le_div_sqrt {n : ℕ} {R r c : ℝ}
    (hr0 : 0 < r) (hrR : r ≤ R / Real.sqrt n) (hc : 1 < c) :
    (n : ℝ) * Real.log c ≤ localMetricEntropy (l1ClosedBall n R) r c ∧
      localMetricEntropy (l1ClosedBall n R) r c ≤ (n : ℝ) * Real.log (1 + 2 * c) :=
  ⟨le_localMetricEntropy_l1ClosedBall_of_le_div_sqrt hr0 hrR hc,
    localMetricEntropy_l1ClosedBall_le_of_le_div_sqrt n R r (by linarith)⟩

private lemma nat_choose_le_exp_mul_div_pow {N m : ℕ} (hm : 1 ≤ m) :
    (N.choose m : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (m : ℝ)) ^ m := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hdesc : (m.factorial : ℝ) * (N.choose m : ℝ) ≤ (N : ℝ) ^ m := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose N m ▸ Nat.descFactorial_le_pow N m)
  have hexp : (m : ℝ) ^ m ≤ (Real.exp 1) ^ m * (m.factorial : ℝ) := by
    have h1 := (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos m)).mp
      (Real.pow_div_factorial_le_exp (m : ℝ) hm_pos.le m)
    rwa [show Real.exp (m : ℝ) = (Real.exp 1) ^ m by
      rw [← mul_one (m : ℝ), Real.exp_nat_mul]] at h1
  rw [div_pow, le_div_iff₀ (by positivity), mul_pow]
  calc (N.choose m : ℝ) * (m : ℝ) ^ m
      ≤ (N.choose m : ℝ) * ((Real.exp 1) ^ m * (m.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (Real.exp 1) ^ m * ((m.factorial : ℝ) * (N.choose m : ℝ)) := by ring
    _ ≤ (Real.exp 1) ^ m * (N : ℝ) ^ m := mul_le_mul_of_nonneg_left hdesc (by positivity)

private lemma exp_one_bounds : (8 / 3 : ℝ) ≤ Real.exp 1 ∧ Real.exp 1 ≤ 3 := by
  refine ⟨?_, ?_⟩
  · have h4 := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 1) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h4
    exact h4
  · have h1 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6 : ℝ) := by
      linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]
    have h2 : (5 / 6 : ℝ) ^ 6 ≤ (Real.exp (-1 / 6 : ℝ)) ^ 6 :=
      pow_le_pow_left₀ (by positivity) h1 6
    rw [← Real.exp_nat_mul] at h2
    have h3 : (6 : ℕ) * (-1 / 6 : ℝ) = -1 := by norm_num
    rw [h3, Real.exp_neg] at h2
    have h5 : (1 / 3 : ℝ) ≤ (Real.exp 1)⁻¹ := (by norm_num : (1 / 3 : ℝ) ≤ (5 / 6) ^ 6).trans h2
    have hexp : 0 < Real.exp 1 := Real.exp_pos 1
    have h6 := mul_le_mul_of_nonneg_right h5 hexp.le
    rw [inv_mul_cancel₀ hexp.ne'] at h6
    linarith

/-- Upper bound on the local metric entropy of `l1ClosedBall n R` in the large-radius regime
`R / √n < r ≤ R` and `1 < c` via Maurey's empirical covering bound. -/
theorem localMetricEntropy_l1ClosedBall_le_of_div_sqrt_lt (n : ℕ) {R r c : ℝ}
    (hR : 0 < R) (hr_gt : R / Real.sqrt n < r) (hr_le : r ≤ R) (hc : 1 < c) :
    localMetricEntropy (l1ClosedBall n R) r c ≤
      20 * c ^ 2 * (R ^ 2 / r ^ 2) * Real.log (Real.exp 1 * n * r ^ 2 / R ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hle := localMetricEntropy_l1ClosedBall_le_of_le_div_sqrt 0 R r (by linarith : 0 ≤ c)
    have hnonneg := localMetricEntropy_nonneg (l1ClosedBall 0 R) r c
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div, Real.log_zero] at hle ⊢
    linarith
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hr : 0 < r := (div_pos hR hsqrt_pos).trans hr_gt
    have hc0 : 0 < c := zero_lt_one.trans hc
    have hR_lt : R < r * Real.sqrt n := (div_lt_iff₀ hsqrt_pos).mp hr_gt
    have hR2_lt : R ^ 2 < (n : ℝ) * r ^ 2 := by
      have hsq : R ^ 2 < (r * Real.sqrt n) ^ 2 := pow_lt_pow_left₀ hR_lt hR.le two_ne_zero
      rwa [mul_pow, Real.sq_sqrt hn_pos.le, mul_comm] at hsq
    let u : ℝ := (n : ℝ) * r ^ 2 / R ^ 2
    have hu_gt : 1 < u := (one_lt_div (sq_pos_of_pos hR)).mpr hR2_lt
    let x : ℝ := 9 * c ^ 2 * R ^ 2 / r ^ 2
    let m : ℕ := ⌈x⌉₊
    have hx_gt : 9 < x := by
      have hc2 : 1 < c ^ 2 := one_lt_pow₀ hc two_ne_zero
      have hRr : 1 ≤ R ^ 2 / r ^ 2 :=
        (one_le_div (sq_pos_of_pos hr)).mpr (pow_le_pow_left₀ hr.le hr_le 2)
      have heq : x = 9 * c ^ 2 * (R ^ 2 / r ^ 2) := by simp only [x]; ring
      rw [heq]; nlinarith
    have hx_le_m : x ≤ (m : ℝ) := Nat.le_ceil x
    have hm_ge : 1 ≤ m := by
      have : (9 : ℝ) < (m : ℝ) := hx_gt.trans_le hx_le_m
      exact_mod_cast (by linarith : (1 : ℝ) ≤ m)
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm_ge
    have hm_le : (m : ℝ) ≤ 10 * c ^ 2 * (R ^ 2 / r ^ 2) := by
      have hlt : (m : ℝ) < x + 1 := Nat.ceil_lt_add_one (by positivity)
      have heq : 10 * c ^ 2 * (R ^ 2 / r ^ 2) = (10 / 9 : ℝ) * x := by simp only [x]; ring
      linarith
    have hpack_le := localPackingNumber_l1ClosedBall_le_choose n hR hr hc0
    have hne : (l1ClosedBall n R).Nonempty := ⟨0, by simp [hR.le]⟩
    have hfin := localPackingNumber_ne_top (l1ClosedBall n R) hr hc0
    rw [localMetricEntropy_eq_log hne hr hc hfin]
    have h1_le : 1 ≤ ((localPackingNumber (l1ClosedBall n R) r c).toNat : ℝ) := by
      have h1 : (1 : ℕ∞) ≤ ((localPackingNumber (l1ClosedBall n R) r c).toNat : ℕ∞) := by
        rw [ENat.natCast_toNat hfin]
        exact one_le_localPackingNumber hne hr.le c
      exact_mod_cast Nat.cast_le (α := ℕ∞).mp h1
    have htoNat_le : ((localPackingNumber (l1ClosedBall n R) r c).toNat : ℝ) ≤
        ((2 * n + m).choose m : ℝ) := by
      have h2 := ENat.toNat_le_toNat hpack_le (ENat.natCast_ne_top _)
      simp only [ENat.toNat_natCast] at h2
      exact_mod_cast h2
    have hchoose_le : ((2 * n + m).choose m : ℝ) ≤
        (Real.exp 1 * ((2 * n + m : ℕ) : ℝ) / (m : ℝ)) ^ m :=
      nat_choose_le_exp_mul_div_pow hm_ge
    have hbase_le : Real.exp 1 * ((2 * n + m : ℕ) : ℝ) / (m : ℝ) ≤ (Real.exp 1 * u) ^ 2 := by
      have h9R : 9 * R ^ 2 / r ^ 2 ≤ (m : ℝ) := by
        have hc2 : 1 ≤ c ^ 2 := one_le_pow₀ hc.le
        have : 9 * R ^ 2 / r ^ 2 ≤ x := by
          dsimp only [x]
          gcongr
          nlinarith
        exact this.trans hx_le_m
      have hfrac : ((2 * n + m : ℕ) : ℝ) / (m : ℝ) ≤ 1 + (2 / 9 : ℝ) * u := by
        push_cast
        rw [add_div, div_self hm_pos.ne', add_comm]
        gcongr
        have h9pos : 0 < 9 * R ^ 2 / r ^ 2 := by positivity
        calc 2 * (n : ℝ) / (m : ℝ)
            ≤ 2 * (n : ℝ) / (9 * R ^ 2 / r ^ 2) :=
              div_le_div_of_nonneg_left (by positivity) h9pos h9R
          _ = (2 / 9 : ℝ) * u := by
              dsimp only [u]; field_simp [hR.ne', hr.ne']
      have hexp2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hu2 : 1 + (2 / 9 : ℝ) * u ≤ Real.exp 1 * u ^ 2 := by
        have hu_sq : u ≤ u ^ 2 := by nlinarith
        nlinarith
      calc Real.exp 1 * ((2 * n + m : ℕ) : ℝ) / (m : ℝ)
          = Real.exp 1 * (((2 * n + m : ℕ) : ℝ) / (m : ℝ)) := mul_div_assoc _ _ _
        _ ≤ Real.exp 1 * (1 + (2 / 9 : ℝ) * u) :=
            mul_le_mul_of_nonneg_left hfrac (Real.exp_pos 1).le
        _ ≤ Real.exp 1 * (Real.exp 1 * u ^ 2) :=
            mul_le_mul_of_nonneg_left hu2 (Real.exp_pos 1).le
        _ = (Real.exp 1 * u) ^ 2 := by ring
    have hpow_le : ((localPackingNumber (l1ClosedBall n R) r c).toNat : ℝ) ≤
        ((Real.exp 1 * u) ^ 2) ^ m :=
      htoNat_le.trans (hchoose_le.trans (pow_le_pow_left₀ (by positivity) hbase_le m))
    have hlog_le := Real.log_le_log (by positivity) hpow_le
    rw [Real.log_pow, Real.log_pow] at hlog_le
    have hlog_pos : 0 ≤ Real.log (Real.exp 1 * u) := by
      refine Real.log_nonneg ?_
      have : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (0 : ℝ), exp_one_bounds.1]
      nlinarith
    have hu_eq : Real.exp 1 * u = Real.exp 1 * n * r ^ 2 / R ^ 2 := by
      dsimp only [u]; ring
    rw [← hu_eq]
    calc Real.log ((localPackingNumber (l1ClosedBall n R) r c).toNat : ℝ)
        ≤ (m : ℝ) * ((2 : ℕ) * Real.log (Real.exp 1 * u)) := hlog_le
      _ = (2 * (m : ℝ)) * Real.log (Real.exp 1 * u) := by push_cast; ring
      _ ≤ (2 * (10 * c ^ 2 * (R ^ 2 / r ^ 2))) * Real.log (Real.exp 1 * u) :=
          mul_le_mul_of_nonneg_right (by linarith) hlog_pos
      _ = 20 * c ^ 2 * (R ^ 2 / r ^ 2) * Real.log (Real.exp 1 * u) := by ring

private def signedBasisVec (n : ℕ) (r : ℝ) (p : Bool × Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j : Fin n ↦ if j = p.2 then (if p.1 then r else -r) else 0

/-- Signed coordinate basis packing: for `n : ℕ`, `0 < r ≤ R`, and `1 ≤ c`, the `2 * n` vectors
`± r e_i` form a closed `(r / c)`-packing in `l1ClosedBall n R ∩ Metric.closedBall 0 r`. -/
theorem two_mul_le_localPackingNumber_l1ClosedBall (n : ℕ) {R r c : ℝ}
    (hr0 : 0 < r) (hrR : r ≤ R) (hc : 1 ≤ c) :
    (2 * n : ℕ∞) ≤ localPackingNumber (l1ClosedBall n R) r c := by
  classical
  have hR0 : 0 ≤ R := hr0.le.trans hrR
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ l1ClosedBall n R := by simp [hR0]
  let S : Finset (EuclideanSpace ℝ (Fin n)) := Finset.univ.image (signedBasisVec n r)
  have hinj : Function.Injective (signedBasisVec n r) := by
    rintro ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ heq
    have hi₁ : signedBasisVec n r (b₁, i₁) i₁ = signedBasisVec n r (b₂, i₂) i₁ :=
      congr_fun (congr_arg WithLp.ofLp heq) i₁
    dsimp only [signedBasisVec] at hi₁
    simp only [↓reduceIte] at hi₁
    have hii : i₁ = i₂ := by
      by_contra hne
      simp only [hne, ↓reduceIte] at hi₁
      cases b₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hi₁ <;> linarith
    subst hii
    simp only [↓reduceIte] at hi₁
    have hb : b₁ = b₂ := by
      cases b₁ <;> cases b₂ <;>
        first | rfl | (simp only [Bool.false_eq_true, ↓reduceIte] at hi₁; linarith)
    rw [hb]
  have hcard : S.card = 2 * n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin]
  have hsub : (S : Set (EuclideanSpace ℝ (Fin n))) ⊆
      l1ClosedBall n R ∩ Metric.closedBall 0 r := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨⟨b, i⟩, _, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [mem_l1ClosedBall_iff, Finset.sum_eq_single i]
      · cases b <;> simp [signedBasisVec, Real.norm_eq_abs, abs_of_pos hr0, hrR]
      · intro j _ hji; simp [signedBasisVec, hji]
      · simp
    · rw [mem_closedBall_zero_iff]
      have hsq : ‖signedBasisVec n r (b, i)‖ ^ 2 = r ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single i]
        · cases b <;> simp [signedBasisVec, Real.norm_eq_abs, sq_abs]
        · intro j _ hji; simp [signedBasisVec, hji]
        · simp
      nlinarith [norm_nonneg (signedBasisVec n r (b, i))]
  have hpack : IsClosedPacking (r / c) (S : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [isClosedPacking_iff]
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨p₁, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨p₂, _, rfl⟩
    have hp : p₁ ≠ p₂ := fun h ↦ hxy (congr_arg _ h)
    rcases p₁ with ⟨b₁, i₁⟩
    rcases p₂ with ⟨b₂, i₂⟩
    have hrc_le : r / c ≤ r := div_le_self hr0.le hc
    have hrc_nonneg : 0 ≤ r / c := by positivity
    have hdist_sq : r ^ 2 ≤ dist (signedBasisVec n r (b₁, i₁))
        (signedBasisVec n r (b₂, i₂)) ^ 2 := by
      rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2]
      by_cases hii : i₁ = i₂
      · subst hii
        have hb : b₁ ≠ b₂ := fun h ↦ hp (congr_arg (·, i₁) h)
        have hterm := Finset.single_le_sum
          (f := fun j : Fin n ↦
            ‖(signedBasisVec n r (b₁, i₁) - signedBasisVec n r (b₂, i₁)) j‖ ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i₁)
        have hval : ‖(signedBasisVec n r (b₁, i₁) - signedBasisVec n r (b₂, i₁)) i₁‖ ^ 2 =
            4 * r ^ 2 := by
          cases b₁ <;> cases b₂
          · exact absurd rfl hb
          · simp [signedBasisVec, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; ring
          · simp [signedBasisVec, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; ring
          · exact absurd rfl hb
        nlinarith
      · have hterm := Finset.single_le_sum
          (f := fun j : Fin n ↦
            ‖(signedBasisVec n r (b₁, i₁) - signedBasisVec n r (b₂, i₂)) j‖ ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i₁)
        have hval : ‖(signedBasisVec n r (b₁, i₁) - signedBasisVec n r (b₂, i₂)) i₁‖ ^ 2 =
            r ^ 2 := by
          cases b₁ <;> simp [signedBasisVec, PiLp.sub_apply, hii, Real.norm_eq_abs, sq_abs]
        linarith
    have hsq : (r / c) ^ 2 ≤ dist (signedBasisVec n r (b₁, i₁))
        (signedBasisVec n r (b₂, i₂)) ^ 2 :=
      (pow_le_pow_left₀ hrc_nonneg hrc_le 2).trans hdist_sq
    nlinarith [dist_nonneg (x := signedBasisVec n r (b₁, i₁)) (y := signedBasisVec n r (b₂, i₂))]
  have hle := (hpack.card_le_closedPackingNumber hsub).trans
    (closedPackingNumber_inter_closedBall_le_localPackingNumber h0_mem r c)
  have hcast : (2 * n : ℕ∞) = (S.card : ℕ∞) := by exact_mod_cast hcard.symm
  exact hcast.trans_le hle

/-- Signed coordinate basis lower bound on `localMetricEntropy (l1ClosedBall n R) r c` for
`1 ≤ n`, `0 < r ≤ R`, and `1 < c`. -/
theorem log_two_mul_le_localMetricEntropy_l1ClosedBall {n : ℕ} (hn : 1 ≤ n) {R r c : ℝ}
    (hr0 : 0 < r) (hrR : r ≤ R) (hc : 1 < c) :
    Real.log (2 * n) ≤ localMetricEntropy (l1ClosedBall n R) r c := by
  have hR0 : 0 ≤ R := hr0.le.trans hrR
  have hne : (l1ClosedBall n R).Nonempty := ⟨0, by simp [hR0]⟩
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hfin := localPackingNumber_ne_top (l1ClosedBall n R) hr0 hc0
  rw [localMetricEntropy_eq_log hne hr0 hc hfin]
  have hpack := two_mul_le_localPackingNumber_l1ClosedBall n hr0 hrR hc.le
  have hcast : ((2 * n : ℕ) : ℕ∞) ≤ localPackingNumber (l1ClosedBall n R) r c := by
    simpa using hpack
  have htoNat := ENat.toNat_le_toNat hcast hfin
  simp only [ENat.toNat_natCast] at htoNat
  have hpos : (0 : ℝ) < 2 * (n : ℝ) := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    linarith
  refine Real.log_le_log hpos ?_
  exact_mod_cast htoNat

/-- Concrete strict-inclusion witness in `EuclideanSpace ℝ (Fin 2)`: the unit `ℓ₁` diamond
`l1ClosedBall 2 1` is a strict subset of the Euclidean unit disk `Metric.closedBall 0 1`
(witnessed by `(4 / 5, 3 / 5)`). -/
theorem l1ClosedBall_ssubset_closedBall_fin_two :
    l1ClosedBall 2 1 ⊂ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  refine ssubset_iff_subset_not_subset.mpr ⟨l1ClosedBall_subset_closedBall 2 1, fun hsub ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4 / 5, 3 / 5]
  have hv_ball : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      norm_num
    nlinarith [norm_nonneg v]
  have hv_l1 : v ∈ l1ClosedBall 2 1 := hsub hv_ball
  rw [mem_l1ClosedBall_iff, Fin.sum_univ_two] at hv_l1
  simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs] at hv_l1
  norm_num at hv_l1

/-- Concrete two-sided local metric entropy witness for the planar unit `ℓ₁` ball
`l1ClosedBall 2 1` at `r = 1, c = 2`:
`Real.log 4 ≤ localMetricEntropy (l1ClosedBall 2 1) 1 2 ≤ 2 * Real.log 5`. -/
theorem localMetricEntropy_l1ClosedBall_fin_two_bounds :
    Real.log 4 ≤ localMetricEntropy (l1ClosedBall 2 1) 1 2 ∧
      localMetricEntropy (l1ClosedBall 2 1) 1 2 ≤ 2 * Real.log 5 := by
  refine ⟨?_, ?_⟩
  · have h := log_two_mul_le_localMetricEntropy_l1ClosedBall (n := 2) (R := 1) (r := 1) (c := 2)
      (by omega) zero_lt_one le_rfl one_lt_two
    norm_num at h
    exact h
  · simpa [show (1 + 2 * (2 : ℝ)) = 5 by norm_num] using
      localMetricEntropy_l1ClosedBall_le_of_le_div_sqrt 2 1 1 (by norm_num : (0 : ℝ) ≤ 2)

end L1Ball

end PaperLib.ProbabilityTheory
