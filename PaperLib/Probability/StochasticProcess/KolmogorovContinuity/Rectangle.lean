module

public import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.DyadicChaining
public import PaperLib.Probability.StochasticProcess.Modification
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Modification
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.Topology.MetricSpace.Holder

/-!
# Two-Parameter Kolmogorov–Chentsov Continuity on Rectangles and `[0, T] × ℝ`

This module proves the two-parameter Kolmogorov–Chentsov Hölder modification theorem on compact
rectangles `Set.Icc a b × Set.Icc c d` (with critical dimension threshold `2 < q` and Hölder
exponents `0 < γ < (q - 2) / p`), constructs the canonical continuous modification
`IsAEKolmogorovProcess.holderModificationRect`, and patches compact-rectangle modifications into
globally jointly continuous locally Hölder modifications on the strip `[0, T] × ℝ`, together with
real-valued Bochner-moment and anisotropic-moment specializations.

## Main declarations

* `dyadicGridRect`, `dyadicGridRect_def`, `mem_dyadicGridRect_iff`, `countable_dyadicGridRect`,
  `dense_dyadicGridRect`: countable dense product dyadic skeleton on `Set.Icc a b × Set.Icc c d`.
* `ProbabilityTheory.IsAEKolmogorovProcess.exists_holderModification_rect`: existence and
  indistinguishability uniqueness of a continuous `γ`-Hölder modification on
  `Set.Icc a b × Set.Icc c d` for all `0 < γ < (q - 2) / p` under `2 < q`.
* `ProbabilityTheory.IsAEKolmogorovProcess.holderModificationRect`,
  `ProbabilityTheory.IsAEKolmogorovProcess.isModification_holderModificationRect`,
  `ProbabilityTheory.IsAEKolmogorovProcess.continuous_holderModificationRect`,
  `ProbabilityTheory.IsAEKolmogorovProcess.memHolder_holderModificationRect`,
  `ProbabilityTheory.IsAEKolmogorovProcess.indistinguishable_holderModificationRect`: canonical
  Hölder-continuous modification on `Set.Icc a b × Set.Icc c d` and its API.
* `ProbabilityTheory.exists_locallyHolder_modification_Icc_prod_real`: global jointly continuous
  and locally `γ`-Hölder modification on `Set.Icc 0 T × ℝ`.
* `ProbabilityTheory.exists_continuous_modification_Icc_prod_real`: curried `ℝ → ℝ → Ω → E`
  form of the global jointly continuous locally Hölder modification on `[0, T] × ℝ`.
* `ProbabilityTheory.exists_continuous_modification_Icc_prod_real_of_moment_bound`,
  `ProbabilityTheory.exists_continuous_modification_Icc_prod_real_of_anisotropic_moment_bound`:
  real-valued Bochner-moment and anisotropic-moment criteria yielding jointly continuous
  modifications on `[0, T] × ℝ`.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Real Topology

/-! ### Two-parameter dyadic skeleton on compact rectangles -/

section DyadicGridRect

/-- The full product dyadic skeleton `D([a, b]) × D([c, d])` inside `Set.Icc a b × Set.Icc c d`. -/
def dyadicGridRect (a b c d : ℝ) : Set (Icc a b × Icc c d) :=
  dyadicGridSet a b ×ˢ dyadicGridSet c d

/-- Unfolded definition of `dyadicGridRect`. -/
theorem dyadicGridRect_def (a b c d : ℝ) :
    dyadicGridRect a b c d = dyadicGridSet a b ×ˢ dyadicGridSet c d := rfl

/-- Membership characterization of `dyadicGridRect`. -/
@[simp, grind =] theorem mem_dyadicGridRect_iff {a b c d : ℝ} {u : Icc a b × Icc c d} :
    u ∈ dyadicGridRect a b c d ↔ u.1 ∈ dyadicGridSet a b ∧ u.2 ∈ dyadicGridSet c d := Iff.rfl

/-- The product dyadic skeleton `dyadicGridRect a b c d` is countable when `a ≤ b` and `c ≤ d`. -/
theorem countable_dyadicGridRect {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (dyadicGridRect a b c d).Countable :=
  (countable_dyadicGridSet hab).prod (countable_dyadicGridSet hcd)

/-- The product dyadic skeleton `dyadicGridRect a b c d` is dense in `Set.Icc a b × Set.Icc c d`
when `a ≤ b` and `c ≤ d`. -/
theorem dense_dyadicGridRect {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    Dense (dyadicGridRect a b c d) :=
  (dense_dyadicGridSet hab).prod (dense_dyadicGridSet hcd)

end DyadicGridRect

/-! ### Private deterministic 2D dyadic chaining on `[0, 1] × [0, 1]` -/

section UnitSquareChaining

private noncomputable def unitDyadicPt (n k : ℕ) (hk : k ≤ 2 ^ n) : Icc (0 : ℝ) 1 :=
  ⟨dyadicGridPt 0 1 n k, dyadicGridPt_mem_Icc zero_le_one n hk⟩

private lemma coe_unitDyadicPt (n k : ℕ) (hk : k ≤ 2 ^ n) :
    (unitDyadicPt n k hk : ℝ) = (k : ℝ) * (2⁻¹ : ℝ) ^ n := by
  simp [unitDyadicPt, dyadicGridPt_def]

private lemma exists_nat_two_inv_pow_bounds_rect {δ : ℝ} {n₀ : ℕ}
    (hδ : 0 < δ) (hhi : δ ≤ (2⁻¹ : ℝ) ^ n₀) :
    ∃ m : ℕ, n₀ ≤ m ∧ (2⁻¹ : ℝ) ^ (m + 1) < δ ∧ δ ≤ (2⁻¹ : ℝ) ^ m := by
  classical
  have hlt : ∃ n : ℕ, (2⁻¹ : ℝ) ^ n < δ := exists_pow_lt_of_lt_one hδ (by norm_num)
  let N := Nat.find hlt; have hN_lt : (2⁻¹ : ℝ) ^ N < δ := Nat.find_spec hlt
  have hN_pos : 0 < N := by
    by_contra h0; rw [show N = 0 by omega, pow_zero] at hN_lt
    linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) (n := n₀)]
  refine ⟨N - 1, ?_, Nat.sub_add_cancel hN_pos ▸ hN_lt,
    le_of_not_gt (Nat.find_min hlt (Nat.sub_lt hN_pos zero_lt_one))⟩
  by_contra hlt_n0
  linarith [pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) (by omega : N ≤ n₀)]

private lemma sum_Ioc_dyadic_rpow_le_rect {C₀ : ℝ} {γ : ℝ≥0} (hC₀ : 0 ≤ C₀) (hγ : 0 < γ)
    (m d : ℕ) :
    C₀ * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) +
      ∑ i ∈ Finset.Ioc m (m + d), C₀ * (2⁻¹ : ℝ) ^ ((i : ℝ) * (γ : ℝ)) ≤
      C₀ / (1 - (2 : ℝ) ^ (-(γ : ℝ))) * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) := by
  set r : ℝ := (2 : ℝ) ^ (-(γ : ℝ)); have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (by exact hγ))
  have hterm (k : ℕ) :
      (2⁻¹ : ℝ) ^ (((m + k : ℕ) : ℝ) * (γ : ℝ)) = (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) * r ^ k := by
    have hr_eq : r ^ k = (2⁻¹ : ℝ) ^ ((k : ℝ) * (γ : ℝ)) := by
      rw [← Real.rpow_natCast r k, ← Real.rpow_mul zero_le_two,
        show (2⁻¹ : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
      congr 1; ring
    rw [hr_eq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2⁻¹)]; congr 1; push_cast; ring
  have hsum_eq : C₀ * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) +
      ∑ i ∈ Finset.Ioc m (m + d), C₀ * (2⁻¹ : ℝ) ^ ((i : ℝ) * (γ : ℝ)) =
      C₀ * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) * ∑ k ∈ Finset.range (d + 1), r ^ k := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show m + (d + 1) = (m + d) + 1 by omega, Finset.sum_Ioc_succ_top (by omega), ← add_assoc,
        ih, show (m + d) + 1 = m + (d + 1) by omega, hterm (d + 1),
        Finset.sum_range_succ (f := fun k ↦ r ^ k) (d + 1)]; ring
  rw [hsum_eq]
  have hgeom := sum_le_hasSum (Finset.range (d + 1)) (fun _ _ ↦ pow_nonneg hr0 _)
    (hasSum_geometric_of_lt_one hr0 hr1)
  exact (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (by ring)

private lemma dist_unitSquare_adjacent_step {E : Type*} [PseudoMetricSpace E]
    {C₀ : ℝ} {γ : ℝ≥0} {n₀ : ℕ} (hC₀ : 0 ≤ C₀)
    {f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → E}
    (hH : ∀ n, n₀ ≤ n → ∀ (j : ℕ) (hj : j < 2 ^ n) (k : ℕ) (hk : k ≤ 2 ^ n),
      dist (f (unitDyadicPt n (j + 1) (Nat.succ_le_of_lt hj), unitDyadicPt n k hk))
        (f (unitDyadicPt n j (Nat.le_of_lt hj), unitDyadicPt n k hk)) ≤
        C₀ * (2⁻¹ : ℝ) ^ ((n : ℝ) * (γ : ℝ)))
    (hV : ∀ n, n₀ ≤ n → ∀ (j : ℕ) (hj : j ≤ 2 ^ n) (k : ℕ) (hk : k < 2 ^ n),
      dist (f (unitDyadicPt n j hj, unitDyadicPt n (k + 1) (Nat.succ_le_of_lt hk)))
        (f (unitDyadicPt n j hj, unitDyadicPt n k (Nat.le_of_lt hk))) ≤
        C₀ * (2⁻¹ : ℝ) ^ ((n : ℝ) * (γ : ℝ)))
    {m : ℕ} (hm : n₀ ≤ m) {k₁ r₁ k₂ r₂ : ℕ}
    (hk₁ : k₁ ≤ 2 ^ m) (hr₁ : r₁ ≤ 2 ^ m) (hk₂ : k₂ ≤ 2 ^ m) (hr₂ : r₂ ≤ 2 ^ m)
    (h1 : k₁ ≤ r₁ + 1 ∧ r₁ ≤ k₁ + 1) (h2 : k₂ ≤ r₂ + 1 ∧ r₂ ≤ k₂ + 1) :
    dist (f (unitDyadicPt m k₁ hk₁, unitDyadicPt m k₂ hk₂))
      (f (unitDyadicPt m r₁ hr₁, unitDyadicPt m r₂ hr₂)) ≤
      2 * C₀ * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) := by
  have hhoriz : dist (f (unitDyadicPt m k₁ hk₁, unitDyadicPt m k₂ hk₂))
      (f (unitDyadicPt m r₁ hr₁, unitDyadicPt m k₂ hk₂)) ≤
      C₀ * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) := by
    rcases (show k₁ = r₁ ∨ r₁ = k₁ + 1 ∨ k₁ = r₁ + 1 by omega) with rfl | h_inc | h_dec
    · rw [dist_self]; positivity
    · have hlt : k₁ < 2 ^ m := by omega
      rw [show unitDyadicPt m r₁ hr₁ = unitDyadicPt m (k₁ + 1) (Nat.succ_le_of_lt hlt) from
        Subtype.ext (by simp [unitDyadicPt, h_inc]), dist_comm]; exact hH m hm k₁ hlt k₂ hk₂
    · have hlt : r₁ < 2 ^ m := by omega
      rw [show unitDyadicPt m k₁ hk₁ = unitDyadicPt m (r₁ + 1) (Nat.succ_le_of_lt hlt) from
        Subtype.ext (by simp [unitDyadicPt, h_dec])]; exact hH m hm r₁ hlt k₂ hk₂
  have hvert : dist (f (unitDyadicPt m r₁ hr₁, unitDyadicPt m k₂ hk₂))
      (f (unitDyadicPt m r₁ hr₁, unitDyadicPt m r₂ hr₂)) ≤
      C₀ * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) := by
    rcases (show k₂ = r₂ ∨ r₂ = k₂ + 1 ∨ k₂ = r₂ + 1 by omega) with rfl | h_inc | h_dec
    · rw [dist_self]; positivity
    · have hlt : k₂ < 2 ^ m := by omega
      rw [show unitDyadicPt m r₂ hr₂ = unitDyadicPt m (k₂ + 1) (Nat.succ_le_of_lt hlt) from
        Subtype.ext (by simp [unitDyadicPt, h_inc]), dist_comm]; exact hV m hm r₁ hr₁ k₂ hlt
    · have hlt : r₂ < 2 ^ m := by omega
      rw [show unitDyadicPt m k₂ hk₂ = unitDyadicPt m (r₂ + 1) (Nat.succ_le_of_lt hlt) from
        Subtype.ext (by simp [unitDyadicPt, h_dec])]; exact hV m hm r₁ hr₁ r₂ hlt
  linarith [dist_triangle (f (unitDyadicPt m k₁ hk₁, unitDyadicPt m k₂ hk₂))
    (f (unitDyadicPt m r₁ hr₁, unitDyadicPt m k₂ hk₂))
    (f (unitDyadicPt m r₁ hr₁, unitDyadicPt m r₂ hr₂))]

private lemma dist_unitSquare_floor_chaining {E : Type*} [PseudoMetricSpace E]
    {C₀ : ℝ} {γ : ℝ≥0} {n₀ : ℕ} (hC₀ : 0 ≤ C₀)
    {f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → E}
    (hH : ∀ n, n₀ ≤ n → ∀ (j : ℕ) (hj : j < 2 ^ n) (k : ℕ) (hk : k ≤ 2 ^ n),
      dist (f (unitDyadicPt n (j + 1) (Nat.succ_le_of_lt hj), unitDyadicPt n k hk))
        (f (unitDyadicPt n j (Nat.le_of_lt hj), unitDyadicPt n k hk)) ≤
        C₀ * (2⁻¹ : ℝ) ^ ((n : ℝ) * (γ : ℝ)))
    (hV : ∀ n, n₀ ≤ n → ∀ (j : ℕ) (hj : j ≤ 2 ^ n) (k : ℕ) (hk : k < 2 ^ n),
      dist (f (unitDyadicPt n j hj, unitDyadicPt n (k + 1) (Nat.succ_le_of_lt hk)))
        (f (unitDyadicPt n j hj, unitDyadicPt n k (Nat.le_of_lt hk))) ≤
        C₀ * (2⁻¹ : ℝ) ^ ((n : ℝ) * (γ : ℝ))) :
    ∀ (d m : ℕ), n₀ ≤ m → ∀ (j₁ j₂ : ℕ) (hj₁ : j₁ ≤ 2 ^ (m + d)) (hj₂ : j₂ ≤ 2 ^ (m + d)),
      dist (f (unitDyadicPt (m + d) j₁ hj₁, unitDyadicPt (m + d) j₂ hj₂))
        (f (unitDyadicPt m (j₁ / 2 ^ d)
              (Nat.div_le_of_le_mul (by rwa [← pow_add, add_comm d m])),
            unitDyadicPt m (j₂ / 2 ^ d)
              (Nat.div_le_of_le_mul (by rwa [← pow_add, add_comm d m])))) ≤
        ∑ i ∈ Finset.Ioc m (m + d), 2 * C₀ * (2⁻¹ : ℝ) ^ ((i : ℝ) * (γ : ℝ)) := by
  intro d; induction d with
  | zero =>
    intro m _ j₁ j₂ hj₁ hj₂
    simp only [Nat.add_zero, pow_zero, Nat.div_one, dist_self, Finset.Ioc_self,
      Finset.sum_empty, le_refl]
  | succ d ih =>
    intro m hm j₁ j₂ hj₁ hj₂
    have hpow : 2 ^ (m + (d + 1)) = 2 ^ (m + d + 1) := by rw [add_assoc]
    set q₁ := j₁ / 2; set q₂ := j₂ / 2
    have hq₁ : q₁ ≤ 2 ^ (m + d) :=
      Nat.div_le_of_le_mul (by rw [← pow_succ']; exact hj₁.trans_eq hpow)
    have hq₂ : q₂ ≤ 2 ^ (m + d) :=
      Nat.div_le_of_le_mul (by rw [← pow_succ']; exact hj₂.trans_eq hpow)
    have h2q₁ : 2 * q₁ ≤ 2 ^ (m + d + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_left 2 hq₁
    have h2q₂ : 2 * q₂ ≤ 2 ^ (m + d + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_left 2 hq₂
    have hstep := dist_unitSquare_adjacent_step hC₀ hH hV (m := m + d + 1) (by omega)
      (hj₁.trans_eq hpow) h2q₁ (hj₂.trans_eq hpow) h2q₂ (by omega) (by omega)
    have heq_src : (unitDyadicPt (m + (d + 1)) j₁ hj₁, unitDyadicPt (m + (d + 1)) j₂ hj₂) =
        (unitDyadicPt (m + d + 1) j₁ (hj₁.trans_eq hpow),
          unitDyadicPt (m + d + 1) j₂ (hj₂.trans_eq hpow)) :=
      Prod.ext (Subtype.ext (by simp [unitDyadicPt, add_assoc]))
        (Subtype.ext (by simp [unitDyadicPt, add_assoc]))
    have heq_mid : (unitDyadicPt (m + d + 1) (2 * q₁) h2q₁,
          unitDyadicPt (m + d + 1) (2 * q₂) h2q₂) =
        (unitDyadicPt (m + d) q₁ hq₁, unitDyadicPt (m + d) q₂ hq₂) :=
      Prod.ext (Subtype.ext (dyadicGridPt_succ_two_mul 0 1 (m + d) q₁))
        (Subtype.ext (dyadicGridPt_succ_two_mul 0 1 (m + d) q₂))
    have hih := ih m hm q₁ q₂ hq₁ hq₂
    have hdiv₁ : q₁ / 2 ^ d = j₁ / 2 ^ (d + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ']
    have hdiv₂ : q₂ / 2 ^ d = j₂ / 2 ^ (d + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ']
    have heq_end :
        (unitDyadicPt m (q₁ / 2 ^ d) (Nat.div_le_of_le_mul (by rwa [← pow_add, add_comm d m])),
          unitDyadicPt m (q₂ / 2 ^ d) (Nat.div_le_of_le_mul (by rwa [← pow_add, add_comm d m]))) =
        (unitDyadicPt m (j₁ / 2 ^ (d + 1))
            (Nat.div_le_of_le_mul (by rwa [← pow_add, add_comm (d + 1) m])),
          unitDyadicPt m (j₂ / 2 ^ (d + 1))
            (Nat.div_le_of_le_mul (by rwa [← pow_add, add_comm (d + 1) m]))) :=
      Prod.ext (Subtype.ext (by simp [unitDyadicPt, hdiv₁]))
        (Subtype.ext (by simp [unitDyadicPt, hdiv₂]))
    have hsum : ∑ i ∈ Finset.Ioc m (m + (d + 1)), 2 * C₀ * (2⁻¹ : ℝ) ^ ((i : ℝ) * (γ : ℝ)) =
        (∑ i ∈ Finset.Ioc m (m + d), 2 * C₀ * (2⁻¹ : ℝ) ^ ((i : ℝ) * (γ : ℝ))) +
          2 * C₀ * (2⁻¹ : ℝ) ^ (((m + d + 1 : ℕ) : ℝ) * (γ : ℝ)) := by
      rw [← add_assoc m d 1, Finset.sum_Ioc_succ_top (by omega)]
    rw [heq_end] at hih; rw [heq_mid] at hstep; rw [heq_src, hsum]
    linarith [dist_triangle
      (f (unitDyadicPt (m + d + 1) j₁ (hj₁.trans_eq hpow),
          unitDyadicPt (m + d + 1) j₂ (hj₂.trans_eq hpow)))
      (f (unitDyadicPt (m + d) q₁ hq₁, unitDyadicPt (m + d) q₂ hq₂))
      (f (unitDyadicPt m (j₁ / 2 ^ (d + 1))
            (Nat.div_le_of_le_mul (by rwa [← pow_add, add_comm (d + 1) m])),
          unitDyadicPt m (j₂ / 2 ^ (d + 1))
            (Nat.div_le_of_le_mul (by rwa [← pow_add, add_comm (d + 1) m]))))]

private lemma nat_div_diff_le_one {m d j l : ℕ}
    (hdist : |(j : ℝ) * (2⁻¹ : ℝ) ^ (m + d) - (l : ℝ) * (2⁻¹ : ℝ) ^ (m + d)| ≤ (2⁻¹ : ℝ) ^ m) :
    j / 2 ^ d ≤ l / 2 ^ d + 1 ∧ l / 2 ^ d ≤ j / 2 ^ d + 1 := by
  have h1 : |(j : ℝ) - (l : ℝ)| ≤ (2 : ℝ) ^ d := by
    refine le_of_mul_le_mul_left (a := (2⁻¹ : ℝ) ^ (m + d)) ?_ (by positivity)
    rw [show (2⁻¹ : ℝ) ^ (m + d) * |(j : ℝ) - (l : ℝ)| =
        |(j : ℝ) * (2⁻¹ : ℝ) ^ (m + d) - (l : ℝ) * (2⁻¹ : ℝ) ^ (m + d)| by
      rw [← sub_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2⁻¹ : ℝ) ^ (m + d)), mul_comm],
      show (2⁻¹ : ℝ) ^ (m + d) * (2 : ℝ) ^ d = (2⁻¹ : ℝ) ^ m by
        rw [pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, mul_one]]
    exact hdist
  have hj_le : j ≤ l + 2 ^ d := by
    have := (abs_sub_le_iff.mp h1).1; exact_mod_cast (by linarith : (j : ℝ) ≤ (l : ℝ) + (2 : ℝ) ^ d)
  have hl_le : l ≤ j + 2 ^ d := by
    have := (abs_sub_le_iff.mp h1).2; exact_mod_cast (by linarith : (l : ℝ) ≤ (j : ℝ) + (2 : ℝ) ^ d)
  have hd_pos : 0 < 2 ^ d := by positivity
  have haux {a b : ℕ} (hab : a ≤ b + 2 ^ d) : a / 2 ^ d ≤ b / 2 ^ d + 1 := by
    have hlt : a < (b / 2 ^ d + 2) * 2 ^ d := by
      have := Nat.lt_div_mul_add (a := b) hd_pos; nlinarith
    have := (Nat.div_lt_iff_lt_mul hd_pos).mpr hlt; omega
  exact ⟨haux hj_le, haux hl_le⟩

private lemma memHolderOn_dyadicGridRect_unit_of_adjacent_bound {E : Type*} [PseudoMetricSpace E]
    {C₀ : ℝ} {γ : ℝ≥0} (n₀ : ℕ) (hC₀ : 0 ≤ C₀) (hγ : 0 < γ)
    {f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → E}
    (hH : ∀ n, n₀ ≤ n → ∀ (j : ℕ) (hj : j < 2 ^ n) (k : ℕ) (hk : k ≤ 2 ^ n),
      dist (f (unitDyadicPt n (j + 1) (Nat.succ_le_of_lt hj), unitDyadicPt n k hk))
        (f (unitDyadicPt n j (Nat.le_of_lt hj), unitDyadicPt n k hk)) ≤
        C₀ * (2⁻¹ : ℝ) ^ ((n : ℝ) * (γ : ℝ)))
    (hV : ∀ n, n₀ ≤ n → ∀ (j : ℕ) (hj : j ≤ 2 ^ n) (k : ℕ) (hk : k < 2 ^ n),
      dist (f (unitDyadicPt n j hj, unitDyadicPt n (k + 1) (Nat.succ_le_of_lt hk)))
        (f (unitDyadicPt n j hj, unitDyadicPt n k (Nat.le_of_lt hk))) ≤
        C₀ * (2⁻¹ : ℝ) ^ ((n : ℝ) * (γ : ℝ))) :
    MemHolderOn γ f (dyadicGridRect 0 1 0 1) := by
  have hγ_pos : (0 : ℝ) < γ := hγ
  have h1q : 0 < 1 - (2 : ℝ) ^ (-(γ : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hγ_pos))
  set Kshort : ℝ := 4 * (2 : ℝ) ^ (γ : ℝ) / (1 - (2 : ℝ) ^ (-(γ : ℝ))) * C₀
  have hshort : ∀ u ∈ dyadicGridRect 0 1 0 1, ∀ v ∈ dyadicGridRect 0 1 0 1,
      dist u v < (2⁻¹ : ℝ) ^ n₀ → dist (f u) (f v) ≤ Kshort * dist u v ^ (γ : ℝ) := by
    intro u hu v hv huv
    rcases eq_or_ne u v with rfl | hne
    · simp only [dist_self, Real.zero_rpow hγ_pos.ne', mul_zero, le_refl]
    obtain ⟨m, hm_ge, hm_lo, hm_hi⟩ := exists_nat_two_inv_pow_bounds_rect (dist_pos.mpr hne) huv.le
    obtain ⟨nu₁, ku₁, hku₁, hxu₁⟩ := mem_dyadicGridSet_iff.mp hu.1
    obtain ⟨nu₂, ku₂, hku₂, hxu₂⟩ := mem_dyadicGridSet_iff.mp hu.2
    obtain ⟨nv₁, kv₁, hkv₁, hxv₁⟩ := mem_dyadicGridSet_iff.mp hv.1
    obtain ⟨nv₂, kv₂, hkv₂, hxv₂⟩ := mem_dyadicGridSet_iff.mp hv.2
    let d := max (max nu₁ nu₂) (max nv₁ nv₂); let r := m + d
    obtain ⟨j₁, hj₁, hxj₁⟩ := mem_dyadicGridLevelSet_iff.mp
      (dyadicGridLevelSet_mono (a := 0) (b := 1) (by omega : nu₁ ≤ r) ⟨ku₁, hku₁, hxu₁⟩)
    obtain ⟨j₂, hj₂, hxj₂⟩ := mem_dyadicGridLevelSet_iff.mp
      (dyadicGridLevelSet_mono (a := 0) (b := 1) (by omega : nu₂ ≤ r) ⟨ku₂, hku₂, hxu₂⟩)
    obtain ⟨l₁, hl₁, hxl₁⟩ := mem_dyadicGridLevelSet_iff.mp
      (dyadicGridLevelSet_mono (a := 0) (b := 1) (by omega : nv₁ ≤ r) ⟨kv₁, hkv₁, hxv₁⟩)
    obtain ⟨l₂, hl₂, hxl₂⟩ := mem_dyadicGridLevelSet_iff.mp
      (dyadicGridLevelSet_mono (a := 0) (b := 1) (by omega : nv₂ ≤ r) ⟨kv₂, hkv₂, hxv₂⟩)
    have hu_eq : u = (unitDyadicPt r j₁ hj₁, unitDyadicPt r j₂ hj₂) :=
      Prod.ext (Subtype.ext hxj₁) (Subtype.ext hxj₂)
    have hv_eq : v = (unitDyadicPt r l₁ hl₁, unitDyadicPt r l₂ hl₂) :=
      Prod.ext (Subtype.ext hxl₁) (Subtype.ext hxl₂)
    have hd1 : |(j₁ : ℝ) * (2⁻¹ : ℝ) ^ r - (l₁ : ℝ) * (2⁻¹ : ℝ) ^ r| ≤ (2⁻¹ : ℝ) ^ m := by
      have h1 : dist u.1 v.1 ≤ (2⁻¹ : ℝ) ^ m := by
        rw [Prod.dist_eq] at hm_hi; exact (le_max_left _ _).trans hm_hi
      rwa [hu_eq, hv_eq, Subtype.dist_eq, Real.dist_eq, coe_unitDyadicPt, coe_unitDyadicPt] at h1
    have hd2 : |(j₂ : ℝ) * (2⁻¹ : ℝ) ^ r - (l₂ : ℝ) * (2⁻¹ : ℝ) ^ r| ≤ (2⁻¹ : ℝ) ^ m := by
      have h2 : dist u.2 v.2 ≤ (2⁻¹ : ℝ) ^ m := by
        rw [Prod.dist_eq] at hm_hi; exact (le_max_right _ _).trans hm_hi
      rwa [hu_eq, hv_eq, Subtype.dist_eq, Real.dist_eq, coe_unitDyadicPt, coe_unitDyadicPt] at h2
    have hk₁ : j₁ / 2 ^ d ≤ 2 ^ m := Nat.div_le_of_le_mul (by rwa [← pow_add, add_comm d m])
    have hk₂ : j₂ / 2 ^ d ≤ 2 ^ m := Nat.div_le_of_le_mul (by rwa [← pow_add, add_comm d m])
    have hr₁ : l₁ / 2 ^ d ≤ 2 ^ m := Nat.div_le_of_le_mul (by rwa [← pow_add, add_comm d m])
    have hr₂ : l₂ / 2 ^ d ≤ 2 ^ m := Nat.div_le_of_le_mul (by rwa [← pow_add, add_comm d m])
    have hchain_u := dist_unitSquare_floor_chaining hC₀ hH hV d m hm_ge j₁ j₂ hj₁ hj₂
    have hchain_v := dist_unitSquare_floor_chaining hC₀ hH hV d m hm_ge l₁ l₂ hl₁ hl₂
    have hmid := dist_unitSquare_adjacent_step hC₀ hH hV hm_ge hk₁ hr₁ hk₂ hr₂
      (nat_div_diff_le_one hd1) (nat_div_diff_le_one hd2)
    have hsum := sum_Ioc_dyadic_rpow_le_rect (C₀ := 2 * C₀) (by positivity) hγ m d
    have htot : dist (f u) (f v) ≤
        4 * C₀ / (1 - (2 : ℝ) ^ (-(γ : ℝ))) * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) := by
      rw [hu_eq, hv_eq]
      have htri1 := dist_triangle
        (f (unitDyadicPt r j₁ hj₁, unitDyadicPt r j₂ hj₂))
        (f (unitDyadicPt m (j₁ / 2 ^ d) hk₁, unitDyadicPt m (j₂ / 2 ^ d) hk₂))
        (f (unitDyadicPt r l₁ hl₁, unitDyadicPt r l₂ hl₂))
      have htri2 := dist_triangle
        (f (unitDyadicPt m (j₁ / 2 ^ d) hk₁, unitDyadicPt m (j₂ / 2 ^ d) hk₂))
        (f (unitDyadicPt m (l₁ / 2 ^ d) hr₁, unitDyadicPt m (l₂ / 2 ^ d) hr₂))
        (f (unitDyadicPt r l₁ hl₁, unitDyadicPt r l₂ hl₂))
      rw [dist_comm (f (unitDyadicPt m (l₁ / 2 ^ d) hr₁, unitDyadicPt m (l₂ / 2 ^ d) hr₂))
        (f (unitDyadicPt r l₁ hl₁, unitDyadicPt r l₂ hl₂))] at htri2
      have h2sum : 2 * (2 * C₀ / (1 - (2 : ℝ) ^ (-(γ : ℝ))) * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ))) =
          4 * C₀ / (1 - (2 : ℝ) ^ (-(γ : ℝ))) * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) := by ring
      linarith [show (0 : ℝ) ≤ 2 * C₀ * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) by positivity]
    have hpow_le : (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) ≤ (2 : ℝ) ^ (γ : ℝ) * dist u v ^ (γ : ℝ) := by
      have hle : (2⁻¹ : ℝ) ^ m ≤ 2 * dist u v := by
        have hstep : (2⁻¹ : ℝ) ^ m = 2 * (2⁻¹ : ℝ) ^ (m + 1) := by rw [pow_succ']; ring
        linarith
      rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
      exact (Real.rpow_le_rpow (by positivity) hle hγ_pos.le).trans_eq
        (Real.mul_rpow zero_le_two dist_nonneg)
    exact htot.trans <| (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans_eq (by
      dsimp only [Kshort]; ring)
  let a₀ : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 :=
    (unitDyadicPt n₀ 0 (Nat.zero_le _), unitDyadicPt n₀ 0 (Nat.zero_le _))
  let g₀ : ℕ → ℕ → ℝ := fun k₁ k₂ ↦
    dist (f (unitDyadicPt n₀ (min k₁ (2 ^ n₀)) (min_le_right ..),
      unitDyadicPt n₀ (min k₂ (2 ^ n₀)) (min_le_right ..))) (f a₀)
  set M_coarse : ℝ := ∑ k₁ ∈ Finset.range (2 ^ n₀ + 1), ∑ k₂ ∈ Finset.range (2 ^ n₀ + 1), g₀ k₁ k₂
  have hdist_a₀ (u : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) (hu : u ∈ dyadicGridRect 0 1 0 1) :
      dist (f u) (f a₀) ≤ M_coarse + 2 * C₀ / (1 - (2 : ℝ) ^ (-(γ : ℝ))) := by
    obtain ⟨n₁, k₁, hk₁, hx₁⟩ := mem_dyadicGridSet_iff.mp hu.1
    obtain ⟨n₂, k₂, hk₂, hx₂⟩ := mem_dyadicGridSet_iff.mp hu.2
    let d := max (max n₁ n₂) n₀ - n₀
    obtain ⟨j₁, hj₁, hxj₁⟩ := mem_dyadicGridLevelSet_iff.mp
      (dyadicGridLevelSet_mono (a := 0) (b := 1) (by omega : n₁ ≤ n₀ + d) ⟨k₁, hk₁, hx₁⟩)
    obtain ⟨j₂, hj₂, hxj₂⟩ := mem_dyadicGridLevelSet_iff.mp
      (dyadicGridLevelSet_mono (a := 0) (b := 1) (by omega : n₂ ≤ n₀ + d) ⟨k₂, hk₂, hx₂⟩)
    have hu_eq : u = (unitDyadicPt (n₀ + d) j₁ hj₁, unitDyadicPt (n₀ + d) j₂ hj₂) :=
      Prod.ext (Subtype.ext hxj₁) (Subtype.ext hxj₂)
    have hq₁ : j₁ / 2 ^ d ≤ 2 ^ n₀ := Nat.div_le_of_le_mul (by rwa [← pow_add, add_comm d n₀])
    have hq₂ : j₂ / 2 ^ d ≤ 2 ^ n₀ := Nat.div_le_of_le_mul (by rwa [← pow_add, add_comm d n₀])
    have hfine : dist (f u) (f (unitDyadicPt n₀ (j₁ / 2 ^ d) hq₁,
        unitDyadicPt n₀ (j₂ / 2 ^ d) hq₂)) ≤ 2 * C₀ / (1 - (2 : ℝ) ^ (-(γ : ℝ))) :=
      ((hu_eq ▸ dist_unitSquare_floor_chaining hC₀ hH hV d n₀ le_rfl j₁ j₂ hj₁ hj₂).trans
        (le_add_of_nonneg_left (by positivity))).trans
        ((sum_Ioc_dyadic_rpow_le_rect (C₀ := 2 * C₀) (by positivity) hγ n₀ d).trans
          ((mul_le_mul_of_nonneg_left
            (Real.rpow_le_one (by norm_num) (by norm_num) (by positivity))
            (by positivity)).trans_eq (mul_one _)))
    have hcoarse : dist (f (unitDyadicPt n₀ (j₁ / 2 ^ d) hq₁,
        unitDyadicPt n₀ (j₂ / 2 ^ d) hq₂)) (f a₀) ≤ M_coarse := by
      rw [show dist (f (unitDyadicPt n₀ (j₁ / 2 ^ d) hq₁,
          unitDyadicPt n₀ (j₂ / 2 ^ d) hq₂)) (f a₀) = g₀ (j₁ / 2 ^ d) (j₂ / 2 ^ d) by
        congr 2; exact Prod.ext (Subtype.ext (by simp [unitDyadicPt, min_eq_left hq₁]))
          (Subtype.ext (by simp [unitDyadicPt, min_eq_left hq₂]))]
      exact (Finset.single_le_sum (f := g₀ (j₁ / 2 ^ d)) (fun _ _ ↦ dist_nonneg)
        (Finset.mem_range.mpr (by omega))).trans
        (Finset.single_le_sum (f := fun k₁ ↦ ∑ k₂ ∈ Finset.range (2 ^ n₀ + 1), g₀ k₁ k₂)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg) (Finset.mem_range.mpr (by omega)))
    linarith [dist_triangle (f u)
      (f (unitDyadicPt n₀ (j₁ / 2 ^ d) hq₁, unitDyadicPt n₀ (j₂ / 2 ^ d) hq₂)) (f a₀)]
  set D : ℝ≥0 := (2 * (M_coarse + 2 * C₀ / (1 - (2 : ℝ) ^ (-(γ : ℝ))))).toNNReal
  set δ : ℝ≥0 := ((2⁻¹ : ℝ) ^ n₀).toNNReal
  refine ⟨Kshort.toNNReal + D * δ ^ (-(γ : ℝ)),
    HolderOnWith.of_dist_lt_of_dist_le (Real.toNNReal_pos.mpr (by positivity))
      (fun u hu v hv huv ↦ ?_) fun u hu v hv ↦ ?_⟩
  · rw [Real.coe_toNNReal _ (by positivity)]; rw [Real.coe_toNNReal _ (by positivity)] at huv
    exact hshort u hu v hv huv
  · have hM : 0 ≤ M_coarse :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg
    rw [Real.coe_toNNReal _ (by positivity)]
    linarith [dist_triangle_right (f u) (f v) (f a₀), hdist_a₀ u hu, hdist_a₀ v hv]

end UnitSquareChaining

namespace ProbabilityTheory

/-! ### Kolmogorov–Chentsov Hölder modification on compact rectangles `[a, b] × [c, d]` -/

section CompactRectModification

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [MetricSpace E]
  {p q : ℝ} {M : ℝ≥0}

private noncomputable def kolmogorovRectSeqExp (p q : ℝ) (m : ℕ) : ℝ≥0 :=
  ((q - 2) / p * ((m : ℝ) + 1) / ((m : ℝ) + 2)).toNNReal

private lemma kolmogorovRectSeqExp_pos {p q : ℝ} (hp : 0 < p) (hq : 2 < q) (m : ℕ) :
    0 < kolmogorovRectSeqExp p q m :=
  have : 0 < q - 2 := sub_pos.mpr hq; Real.toNNReal_pos.mpr (by positivity)

private lemma coe_kolmogorovRectSeqExp_lt {p q : ℝ} (hp : 0 < p) (hq : 2 < q) (m : ℕ) :
    (kolmogorovRectSeqExp p q m : ℝ) < (q - 2) / p := by
  have h1 : 0 < (q - 2) / p := div_pos (sub_pos.mpr hq) hp
  rw [kolmogorovRectSeqExp, Real.coe_toNNReal _ (by positivity)]
  have hm : ((m : ℝ) + 1) / ((m : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  linarith [mul_lt_mul_of_pos_left hm h1,
    show (q - 2) / p * ((m : ℝ) + 1) / ((m : ℝ) + 2) =
      (q - 2) / p * (((m : ℝ) + 1) / ((m : ℝ) + 2)) by ring]

private lemma exists_le_kolmogorovRectSeqExp {p q : ℝ} (hp : 0 < p) (hq : 2 < q)
    {γ : ℝ≥0} (hγ : (γ : ℝ) < (q - 2) / p) : ∃ m : ℕ, γ ≤ kolmogorovRectSeqExp p q m := by
  have htop : 0 < (q - 2) / p := div_pos (sub_pos.mpr hq) hp
  have hgap : 0 < (q - 2) / p - (γ : ℝ) := sub_pos.mpr hγ
  obtain ⟨m, hm⟩ := exists_nat_gt (((q - 2) / p) / ((q - 2) / p - (γ : ℝ)))
  refine ⟨m, ?_⟩
  rw [← NNReal.coe_le_coe, kolmogorovRectSeqExp, Real.coe_toNNReal _ (by positivity),
    le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 2)]
  nlinarith [(div_lt_iff₀ hgap).mp hm, γ.coe_nonneg]

private lemma measure_unitSquare_edge_ge_le {X : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → Ω → E}
    (hX : IsAEKolmogorovProcess X P p q M) {n : ℕ} {γ : ℝ}
    {u v : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1} (hed : edist u v = ENNReal.ofReal ((2⁻¹ : ℝ) ^ n)) :
    P {ω | (2⁻¹ : ℝ) ^ ((n : ℝ) * γ) ≤ dist (X u ω) (X v ω)} ≤
      (M : ℝ≥0∞) * ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((n : ℝ) * (q - p * γ))) := by
  have hp : 0 < p := hX.p_pos; have hε_pos : 0 < (2⁻¹ : ℝ) ^ ((n : ℝ) * γ) := by positivity
  set ε : ℝ≥0∞ := ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((n : ℝ) * γ))
  have hεp_ne_zero : ε ^ p ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hε_pos) ENNReal.ofReal_ne_top).ne'
  have hεp_ne_top : ε ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top
  have hsub : {ω | (2⁻¹ : ℝ) ^ ((n : ℝ) * γ) ≤ dist (X u ω) (X v ω)} ⊆
      {ω | ε ^ p ≤ edist (X u ω) (X v ω) ^ p} := fun ω hω ↦
    ENNReal.rpow_le_rpow (edist_dist (X u ω) (X v ω) ▸ ENNReal.ofReal_le_ofReal hω) hp.le
  have hεp_eq : (ε ^ p)⁻¹ = ENNReal.ofReal ((2⁻¹ : ℝ) ^ (-(n : ℝ) * p * γ)) := by
    rw [ENNReal.ofReal_rpow_of_pos hε_pos, ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num),
      show -((n : ℝ) * γ * p) = -(n : ℝ) * p * γ by ring]
  have h2nq : ENNReal.ofReal ((2⁻¹ : ℝ) ^ n) ^ q = ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((n : ℝ) * q)) := by
    rw [ENNReal.ofReal_rpow_of_pos (by positivity),
      ← Real.rpow_natCast (2⁻¹ : ℝ) n, ← Real.rpow_mul (by norm_num)]
  have hmul : ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((n : ℝ) * q)) *
      ENNReal.ofReal ((2⁻¹ : ℝ) ^ (-(n : ℝ) * p * γ)) =
      ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((n : ℝ) * (q - p * γ))) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num),
      show (n : ℝ) * q + -(n : ℝ) * p * γ = (n : ℝ) * (q - p * γ) by ring]
  refine ((measure_mono hsub).trans
    (meas_ge_le_lintegral_div (hX.aemeasurable_edist.pow_const p) hεp_ne_zero hεp_ne_top)).trans
    ((ENNReal.div_le_div_right (hX.kolmogorovCondition u v) (ε ^ p)).trans_eq ?_)
  rw [hed, h2nq, div_eq_mul_inv, hεp_eq, mul_assoc, hmul]

private lemma ae_eventually_unitSquare_adjacent_lt {X : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → Ω → E}
    (hX : IsAEKolmogorovProcess X P p q M) {γ : ℝ} (hγ : γ < (q - 2) / p) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      (∀ (j : ℕ) (hj : j < 2 ^ n) (k : ℕ) (hk : k ≤ 2 ^ n),
        dist (X (unitDyadicPt n (j + 1) (Nat.succ_le_of_lt hj), unitDyadicPt n k hk) ω)
          (X (unitDyadicPt n j (Nat.le_of_lt hj), unitDyadicPt n k hk) ω) <
          (2⁻¹ : ℝ) ^ ((n : ℝ) * γ)) ∧
      (∀ (j : ℕ) (hj : j ≤ 2 ^ n) (k : ℕ) (hk : k < 2 ^ n),
        dist (X (unitDyadicPt n j hj, unitDyadicPt n (k + 1) (Nat.succ_le_of_lt hk)) ω)
          (X (unitDyadicPt n j hj, unitDyadicPt n k (Nat.le_of_lt hk)) ω) <
          (2⁻¹ : ℝ) ^ ((n : ℝ) * γ)) := by
  have hp : 0 < p := hX.p_pos
  have hexp_pos : 0 < q - 2 - p * γ := by linarith [(lt_div_iff₀ hp).mp hγ]
  set r : ℝ≥0∞ := ENNReal.ofReal ((2⁻¹ : ℝ) ^ (q - 2 - p * γ))
  have hr_lt_one : r < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
      (Real.rpow_lt_one (by norm_num) (by norm_num) hexp_pos)
  have hcard_mul (n : ℕ) :
      ((2 ^ n * (2 ^ n + 1) : ℕ) : ℝ≥0∞) *
          ((M : ℝ≥0∞) * ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((n : ℝ) * (q - p * γ)))) ≤
        2 * (M : ℝ≥0∞) * r ^ n := by
    have hnat : 2 ^ n * (2 ^ n + 1) ≤ 2 * (2 ^ n * 2 ^ n) := by
      have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; nlinarith
    have hle_cast : ((2 ^ n * (2 ^ n + 1) : ℕ) : ℝ≥0∞) ≤
        2 * ENNReal.ofReal ((2 : ℝ) ^ (2 * n)) :=
      (Nat.cast_le.mpr hnat).trans_eq <| by
        rw [← pow_add, ← two_mul, Nat.cast_mul, Nat.cast_ofNat, ENNReal.ofReal_pow zero_le_two,
          ENNReal.ofReal_ofNat, Nat.cast_pow, Nat.cast_ofNat]
    have hrn : r ^ n = ENNReal.ofReal ((2 : ℝ) ^ (2 * n) *
        (2⁻¹ : ℝ) ^ ((n : ℝ) * (q - p * γ))) := by
      rw [← ENNReal.ofReal_pow (by positivity),
        ← Real.rpow_natCast ((2⁻¹ : ℝ) ^ (q - 2 - p * γ)) n, ← Real.rpow_mul (by norm_num)]
      congr 1
      rw [show (2 : ℝ) ^ (2 * n) = (2⁻¹ : ℝ) ^ (-(2 * (n : ℝ))) by
        rw [Real.rpow_neg (by norm_num), show (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast, inv_pow, inv_inv], ← Real.rpow_add (by norm_num)]
      congr 1; ring
    calc ((2 ^ n * (2 ^ n + 1) : ℕ) : ℝ≥0∞) *
          ((M : ℝ≥0∞) * ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((n : ℝ) * (q - p * γ))))
      _ ≤ (2 * ENNReal.ofReal ((2 : ℝ) ^ (2 * n))) *
          ((M : ℝ≥0∞) * ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((n : ℝ) * (q - p * γ)))) := by gcongr
      _ = 2 * (M : ℝ≥0∞) * (ENNReal.ofReal ((2 : ℝ) ^ (2 * n)) *
          ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((n : ℝ) * (q - p * γ)))) := by ring
      _ = 2 * (M : ℝ≥0∞) * r ^ n := by rw [← ENNReal.ofReal_mul (by positivity), hrn]
  let badH (n : ℕ) : Set Ω := {ω | ∃ (j : ℕ) (hj : j < 2 ^ n) (k : ℕ) (hk : k ≤ 2 ^ n),
    (2⁻¹ : ℝ) ^ ((n : ℝ) * γ) ≤
      dist (X (unitDyadicPt n (j + 1) (Nat.succ_le_of_lt hj), unitDyadicPt n k hk) ω)
        (X (unitDyadicPt n j (Nat.le_of_lt hj), unitDyadicPt n k hk) ω)}
  let badV (n : ℕ) : Set Ω := {ω | ∃ (j : ℕ) (hj : j ≤ 2 ^ n) (k : ℕ) (hk : k < 2 ^ n),
    (2⁻¹ : ℝ) ^ ((n : ℝ) * γ) ≤
      dist (X (unitDyadicPt n j hj, unitDyadicPt n (k + 1) (Nat.succ_le_of_lt hk)) ω)
        (X (unitDyadicPt n j hj, unitDyadicPt n k (Nat.le_of_lt hk)) ω)}
  have hbadH_le (n : ℕ) : P (badH n) ≤ 2 * (M : ℝ≥0∞) * r ^ n := by
    let E_idx : Fin (2 ^ n) × Fin (2 ^ n + 1) → Set Ω := fun idx ↦
      {ω | (2⁻¹ : ℝ) ^ ((n : ℝ) * γ) ≤
        dist (X (unitDyadicPt n (idx.1.1 + 1) (Nat.succ_le_of_lt idx.1.2),
            unitDyadicPt n idx.2.1 (Nat.le_of_lt_succ idx.2.2)) ω)
          (X (unitDyadicPt n idx.1.1 (Nat.le_of_lt idx.1.2),
            unitDyadicPt n idx.2.1 (Nat.le_of_lt_succ idx.2.2)) ω)}
    have hsub : badH n ⊆ ⋃ idx : Fin (2 ^ n) × Fin (2 ^ n + 1), E_idx idx :=
      fun _ ⟨j, hj, k, hk, hω⟩ ↦ mem_iUnion.mpr ⟨(⟨j, hj⟩, ⟨k, Nat.lt_succ_of_le hk⟩), hω⟩
    refine ((measure_mono hsub).trans (measure_iUnion_fintype_le P E_idx)).trans
      ((Finset.sum_le_sum fun idx _ ↦ measure_unitSquare_edge_ge_le hX <| by
        rw [Prod.edist_eq, edist_self, max_eq_left zero_le, edist_dist, Subtype.dist_eq,
          Real.dist_eq, coe_unitDyadicPt, coe_unitDyadicPt]; push_cast
        rw [show ((idx.1.1 : ℝ) + 1) * (2⁻¹ : ℝ) ^ n - (idx.1.1 : ℝ) * (2⁻¹ : ℝ) ^ n =
            (2⁻¹ : ℝ) ^ n by ring, abs_of_pos (by positivity)]).trans ?_)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul] using hcard_mul n
  have hbadV_le (n : ℕ) : P (badV n) ≤ 2 * (M : ℝ≥0∞) * r ^ n := by
    let E_idx : Fin (2 ^ n + 1) × Fin (2 ^ n) → Set Ω := fun idx ↦
      {ω | (2⁻¹ : ℝ) ^ ((n : ℝ) * γ) ≤
        dist (X (unitDyadicPt n idx.1.1 (Nat.le_of_lt_succ idx.1.2),
            unitDyadicPt n (idx.2.1 + 1) (Nat.succ_le_of_lt idx.2.2)) ω)
          (X (unitDyadicPt n idx.1.1 (Nat.le_of_lt_succ idx.1.2),
            unitDyadicPt n idx.2.1 (Nat.le_of_lt idx.2.2)) ω)}
    have hsub : badV n ⊆ ⋃ idx : Fin (2 ^ n + 1) × Fin (2 ^ n), E_idx idx :=
      fun _ ⟨j, hj, k, hk, hω⟩ ↦ mem_iUnion.mpr ⟨(⟨j, Nat.lt_succ_of_le hj⟩, ⟨k, hk⟩), hω⟩
    refine ((measure_mono hsub).trans (measure_iUnion_fintype_le P E_idx)).trans
      ((Finset.sum_le_sum fun idx _ ↦ measure_unitSquare_edge_ge_le hX <| by
        rw [Prod.edist_eq, edist_self, max_eq_right zero_le, edist_dist, Subtype.dist_eq,
          Real.dist_eq, coe_unitDyadicPt, coe_unitDyadicPt]; push_cast
        rw [show ((idx.2.1 : ℝ) + 1) * (2⁻¹ : ℝ) ^ n - (idx.2.1 : ℝ) * (2⁻¹ : ℝ) ^ n =
            (2⁻¹ : ℝ) ^ n by ring, abs_of_pos (by positivity)]).trans ?_)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, mul_comm (2 ^ n + 1) (2 ^ n)] using hcard_mul n
  have hsum_fin : (∑' n : ℕ, P (badH n ∪ badV n)) < ∞ := by
    have hstep (n : ℕ) : P (badH n ∪ badV n) ≤ (4 * (M : ℝ≥0∞)) * r ^ n :=
      (measure_union_le _ _).trans <| (add_le_add (hbadH_le n) (hbadV_le n)).trans_eq (by ring)
    exact (ENNReal.tsum_mul_left ▸ tsum_le_tsum hstep).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.coe_lt_top)
        (tsum_geometric_lt_top.mpr hr_lt_one))
  filter_upwards [ae_eventually_notMem hsum_fin.ne] with ω hω
  filter_upwards [hω] with n hn
  exact ⟨fun j hj k hk ↦ lt_of_not_ge fun hge ↦ hn (Or.inl ⟨j, hj, k, hk, hge⟩),
    fun j hj k hk ↦ lt_of_not_ge fun hge ↦ hn (Or.inr ⟨j, hj, k, hk, hge⟩)⟩

variable [CompleteSpace E] [Nonempty E]

private lemma exists_holderModification_unitSquare
    {X : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → Ω → E}
    (hX : IsAEKolmogorovProcess X P p q M) (hq : 2 < q) :
    ∃ Y : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → Ω → E,
      IsModification P X Y ∧ (∀ ω, Continuous (Y · ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (q - 2) / p → MemHolder γ (Y · ω)) := by
  classical
  have hgood_ae : ∀ᵐ ω ∂P, ∀ m : ℕ,
      MemHolderOn (kolmogorovRectSeqExp p q m) (X · ω) (dyadicGridRect 0 1 0 1) := by
    rw [ae_all_iff]; intro m; have hpos := kolmogorovRectSeqExp_pos hX.p_pos hq m
    filter_upwards [ae_eventually_unitSquare_adjacent_lt hX
      (coe_kolmogorovRectSeqExp_lt hX.p_pos hq m)] with ω hω
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hω
    exact memHolderOn_dyadicGridRect_unit_of_adjacent_bound n₀ zero_le_one hpos
      (fun n hn j hj k hk ↦ by simpa only [one_mul] using ((hn₀ n hn).1 j hj k hk).le)
      (fun n hn j hj k hk ↦ by simpa only [one_mul] using ((hn₀ n hn).2 j hj k hk).le)
  have hdense := dense_dyadicGridRect zero_le_one zero_le_one
  have hi := isUniformInducing_val (dyadicGridRect 0 1 0 1)
  have hd := hdense.denseRange_val
  let Y : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → Ω → E := fun u ω ↦
    if ∀ m : ℕ, MemHolderOn (kolmogorovRectSeqExp p q m) (X · ω) (dyadicGridRect 0 1 0 1) then
      (hi.isDenseInducing hd).extend ((dyadicGridRect 0 1 0 1).domRestrict (X · ω)) u
    else Classical.arbitrary E
  have : BoundedSpace (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) := ⟨isCompact_univ.isBounded⟩
  have hY_hold (ω : Ω) (γ : ℝ≥0) (hγ₀ : 0 < (γ : ℝ)) (hγ : (γ : ℝ) < (q - 2) / p) :
      MemHolder γ (Y · ω) := by
    by_cases hgood :
        ∀ m : ℕ, MemHolderOn (kolmogorovRectSeqExp p q m) (X · ω) (dyadicGridRect 0 1 0 1)
    · obtain ⟨m, hm⟩ := exists_le_kolmogorovRectSeqExp hX.p_pos hq hγ
      obtain ⟨C, hC⟩ := hgood m
      have hm_pos : 0 < kolmogorovRectSeqExp p q m := (NNReal.coe_pos.mp hγ₀).trans_le hm
      obtain ⟨g, hg_hold, hg_eq⟩ := hC.extend_of_dense hdense
      have hu := hC.holderWith.uniformContinuous hm_pos
      set ext_fn := (hi.isDenseInducing hd).extend ((dyadicGridRect 0 1 0 1).domRestrict (X · ω))
      have hext_eq : EqOn ext_fn (X · ω) (dyadicGridRect 0 1 0 1) :=
        fun s hs ↦ uniformly_extend_of_ind hi hd hu ⟨s, hs⟩
      have hg_ext : ext_fn = g := Continuous.ext_on hdense
        (uniformContinuous_uniformly_extend hi hd hu).continuous (hg_hold.continuous hm_pos)
        (hext_eq.trans hg_eq)
      have hpath_eq : (Y · ω) = g := funext fun u ↦ by
        simp only [Y, ite_eq_left hgood, ext_fn] at hg_ext ⊢; exact congr_fun hg_ext u
      rw [hpath_eq]; exact hg_hold.memHolder.of_le hm
    · rw [show (Y · ω) = fun _ ↦ Classical.arbitrary E from
        funext fun u ↦ by simp only [Y, ite_eq_right hgood]]; exact memHolder_const'
  have hY_cont (ω : Ω) : Continuous (Y · ω) := by
    have hpos := kolmogorovRectSeqExp_pos hX.p_pos hq 0
    obtain ⟨_, hC⟩ := hY_hold ω (kolmogorovRectSeqExp p q 0) (NNReal.coe_pos.mpr hpos)
      (coe_kolmogorovRectSeqExp_lt hX.p_pos hq 0)
    exact hC.continuous hpos
  have hY_mod : IsModification P X Y := isModification_iff.mpr fun u ↦ by
    obtain ⟨seq, hseq_mem, hseq_tendsto⟩ :=
      mem_closure_iff_seq_limit.mp (hdense.closure_eq.symm ▸ mem_univ u)
    obtain ⟨ns, hns_mono, hns_ae⟩ :=
      ((isContinuousInMeasureAt_iff_tendstoInMeasure.mp (hX.isContinuousInMeasureAt u)).comp
        hseq_tendsto).exists_seq_tendsto_ae
    filter_upwards [hgood_ae, hns_ae] with ω hgood hω_lim
    obtain ⟨_, hC⟩ := hgood 0
    have hu := hC.holderWith.uniformContinuous (kolmogorovRectSeqExp_pos hX.p_pos hq 0)
    have hext_eq (k : ℕ) : Y (seq (ns k)) ω = X (seq (ns k)) ω := by
      simp only [Y, ite_eq_left hgood]
      exact uniformly_extend_of_ind hi hd hu ⟨seq (ns k), hseq_mem (ns k)⟩
    exact tendsto_nhds_unique hω_lim ((((hY_cont ω).tendsto u).comp
      (hseq_tendsto.comp hns_mono.tendsto_atTop)).congr hext_eq)
  exact ⟨Y, hY_mod, hY_cont, hY_hold⟩

private def unitSquareToRect {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (u : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) : Icc a b × Icc c d :=
  (⟨a + u.1.1 * (b - a), ⟨le_add_of_nonneg_right (mul_nonneg u.1.2.1 (sub_nonneg.mpr hab)),
      by nlinarith [u.1.2.2, sub_nonneg.mpr hab]⟩⟩,
   ⟨c + u.2.1 * (d - c), ⟨le_add_of_nonneg_right (mul_nonneg u.2.2.1 (sub_nonneg.mpr hcd)),
      by nlinarith [u.2.2.2, sub_nonneg.mpr hcd]⟩⟩)

private noncomputable def rectToUnitSquare {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (u : Icc a b × Icc c d) : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 :=
  (⟨(u.1.1 - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr u.1.2.1) (sub_pos.mpr hab).le,
      (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right u.1.2.2 a)⟩⟩,
   ⟨(u.2.1 - c) / (d - c), ⟨div_nonneg (sub_nonneg.mpr u.2.2.1) (sub_pos.mpr hcd).le,
      (div_le_one (sub_pos.mpr hcd)).mpr (sub_le_sub_right u.2.2.2 c)⟩⟩)

private lemma unitSquareToRect_rectToUnitSquare {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (u : Icc a b × Icc c d) :
    unitSquareToRect hab.le hcd.le (rectToUnitSquare hab hcd u) = u :=
  Prod.ext (Subtype.ext (by
      simp [unitSquareToRect, rectToUnitSquare, div_mul_cancel₀ _ (sub_pos.mpr hab).ne']))
    (Subtype.ext (by
      simp [unitSquareToRect, rectToUnitSquare, div_mul_cancel₀ _ (sub_pos.mpr hcd).ne']))

private lemma lipschitzWith_unitSquareToRect {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    LipschitzWith (max (b - a) (d - c)).toNNReal (unitSquareToRect hab hcd) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab; have hdc : 0 ≤ d - c := sub_nonneg.mpr hcd
  have hmax : 0 ≤ max (b - a) (d - c) := le_max_of_le_left hba
  rw [Real.coe_toNNReal _ hmax, Prod.dist_eq, Prod.dist_eq]; refine max_le ?_ ?_
  · change |a + u.1.1 * (b - a) - (a + v.1.1 * (b - a))| ≤ _
    rw [show a + u.1.1 * (b - a) - (a + v.1.1 * (b - a)) = (u.1.1 - v.1.1) * (b - a) by ring,
      abs_mul, abs_of_nonneg hba, mul_comm]
    exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (abs_nonneg _) hmax
  · change |c + u.2.1 * (d - c) - (c + v.2.1 * (d - c))| ≤ _
    rw [show c + u.2.1 * (d - c) - (c + v.2.1 * (d - c)) = (u.2.1 - v.2.1) * (d - c) by ring,
      abs_mul, abs_of_nonneg hdc, mul_comm]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) hmax

private lemma lipschitzWith_rectToUnitSquare {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    LipschitzWith (max (b - a)⁻¹ (d - c)⁻¹).toNNReal (rectToUnitSquare hab hcd) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  have hba : 0 < b - a := sub_pos.mpr hab; have hdc : 0 < d - c := sub_pos.mpr hcd
  have hmax : 0 ≤ max (b - a)⁻¹ (d - c)⁻¹ := le_max_of_le_left (inv_nonneg.mpr hba.le)
  rw [Real.coe_toNNReal _ hmax, Prod.dist_eq, Prod.dist_eq]; refine max_le ?_ ?_
  · change |(u.1.1 - a) / (b - a) - (v.1.1 - a) / (b - a)| ≤ _
    rw [show (u.1.1 - a) / (b - a) - (v.1.1 - a) / (b - a) = (b - a)⁻¹ * (u.1.1 - v.1.1) by ring,
      abs_mul, abs_of_pos (inv_pos.mpr hba)]
    exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (abs_nonneg _) hmax
  · change |(u.2.1 - c) / (d - c) - (v.2.1 - c) / (d - c)| ≤ _
    rw [show (u.2.1 - c) / (d - c) - (v.2.1 - c) / (d - c) = (d - c)⁻¹ * (u.2.1 - v.2.1) by ring,
      abs_mul, abs_of_pos (inv_pos.mpr hdc)]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) hmax

private lemma exists_holderModification_of_iso_Icc
    {T : Type*} [PseudoMetricSpace T] [SeparableSpace T] {x y : ℝ} (hxy : x ≤ y)
    {X : T → Ω → E} (hX : IsAEKolmogorovProcess X P p q M) (hq : 2 < q)
    {ι : Icc x y → T} {proj : T → Icc x y} (hι : Isometry ι) (hproj : Isometry proj)
    (hinv : ∀ u, ι (proj u) = u) :
    ∃ Y : T → Ω → E, IsModification P X Y ∧ (∀ ω, Continuous (Y · ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (q - 2) / p → MemHolder γ (Y · ω)) ∧
      (∀ Z : T → Ω → E, IsModification P X Z → (∀ᵐ ω ∂P, Continuous (Z · ω)) → Z ≡ᵐ[P] Y) := by
  have hX1 : IsAEKolmogorovProcess (fun s ↦ X (ι s)) P p q M := by
    simpa using hX.comp_lipschitzWith hι.lipschitzWith
  obtain ⟨Y₁, hY₁_mod, hY₁_cont, hY₁_hold, _⟩ :=
    hX1.exists_holderModification_Icc hxy (by linarith : 1 < q)
  refine ⟨fun u ω ↦ Y₁ (proj u) ω,
    isModification_iff.mpr fun u ↦ by simpa [hinv u] using hY₁_mod (proj u),
    fun ω ↦ (hY₁_cont ω).comp hproj.continuous, fun ω γ hγ₀ hγ ↦ ?_,
    fun _ hZ hZc ↦ (hZ.symm.trans (isModification_iff.mpr fun u ↦ by
      simpa [hinv u] using hY₁_mod (proj u))).indistinguishable_of_continuous hZc
      (.of_forall fun ω ↦ (hY₁_cont ω).comp hproj.continuous)⟩
  obtain ⟨C, hC⟩ := hY₁_hold ω γ hγ₀ (hγ.trans (div_lt_div_of_pos_right (by linarith) hX.p_pos))
  exact ⟨C, fun u v ↦ by simpa [hproj.edist_eq] using hC (proj u) (proj v)⟩

/-- **Two-Parameter Kolmogorov–Chentsov Hölder Modification Theorem on Compact Rectangles**:
every process `X : (Set.Icc a b × Set.Icc c d) → Ω → E` (`a ≤ b`, `c ≤ d`) into a complete
nonempty metric space satisfying `IsAEKolmogorovProcess X P p q M` with `2 < q` admits a
modification `Y` whose sample paths are everywhere continuous and `γ`-Hölder continuous on
`Set.Icc a b × Set.Icc c d` for all `0 < γ < (q - 2) / p`, and any two modifications with
`P`-almost surely continuous paths are `P`-indistinguishable. -/
theorem IsAEKolmogorovProcess.exists_holderModification_rect
    {a b c d : ℝ} {X : (Icc a b × Icc c d) → Ω → E}
    (hab : a ≤ b) (hcd : c ≤ d) (hX : IsAEKolmogorovProcess X P p q M) (hq : 2 < q) :
    ∃ Y : (Icc a b × Icc c d) → Ω → E,
      IsModification P X Y ∧ (∀ ω, Continuous (Y · ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (q - 2) / p → MemHolder γ (Y · ω)) ∧
      (∀ Z : (Icc a b × Icc c d) → Ω → E, IsModification P X Z →
        (∀ᵐ ω ∂P, Continuous (Z · ω)) → Z ≡ᵐ[P] Y) := by
  by_cases hlt₁ : a < b
  · by_cases hlt₂ : c < d
    · have hφ := lipschitzWith_unitSquareToRect hab hcd
      have hψ := lipschitzWith_rectToUnitSquare hlt₁ hlt₂
      obtain ⟨Y₀, hY₀_mod, hY₀_cont, hY₀_hold⟩ :=
        exists_holderModification_unitSquare (hX.comp_lipschitzWith hφ) hq
      let Y : (Icc a b × Icc c d) → Ω → E := fun u ω ↦ Y₀ (rectToUnitSquare hlt₁ hlt₂ u) ω
      have hY_mod : IsModification P X Y := isModification_iff.mpr fun u ↦ by
        simpa [Y, unitSquareToRect_rectToUnitSquare hlt₁ hlt₂ u] using
          hY₀_mod (rectToUnitSquare hlt₁ hlt₂ u)
      have hY_cont (ω : Ω) : Continuous (Y · ω) := (hY₀_cont ω).comp hψ.continuous
      have hY_hold (ω : Ω) (γ : ℝ≥0) (hγ₀ : 0 < (γ : ℝ)) (hγ : (γ : ℝ) < (q - 2) / p) :
          MemHolder γ (Y · ω) := by
        obtain ⟨C, hC⟩ := hY₀_hold ω γ hγ₀ hγ
        refine ⟨C * (max (b - a)⁻¹ (d - c)⁻¹).toNNReal ^ (γ : ℝ), ?_⟩
        simpa only [Function.comp_def, mul_one] using hC.comp hψ.holderWith
      exact ⟨Y, hY_mod, hY_cont, hY_hold, fun _ hZ hZc ↦
        (hZ.symm.trans hY_mod).indistinguishable_of_continuous hZc (.of_forall hY_cont)⟩
    · have hcd_eq : c = d := hcd.antisymm (not_lt.mp hlt₂)
      exact exists_holderModification_of_iso_Icc hab hX hq
        (ι := fun t ↦ (t, ⟨c, ⟨le_rfl, hcd⟩⟩)) (proj := Prod.fst)
        (Isometry.of_dist_eq fun _ _ ↦ by simp [Prod.dist_eq])
        (Isometry.of_dist_eq fun u v ↦ by
          have hu : u.2.1 = c := (u.2.2.1.antisymm (hcd_eq ▸ u.2.2.2)).symm
          have hv : v.2.1 = c := (v.2.2.1.antisymm (hcd_eq ▸ v.2.2.2)).symm
          simp [Prod.dist_eq, Subtype.dist_eq, hu, hv])
        fun u ↦ Prod.ext rfl (Subtype.ext (u.2.2.1.antisymm (hcd_eq ▸ u.2.2.2)))
  · have hab_eq : a = b := hab.antisymm (not_lt.mp hlt₁)
    exact exists_holderModification_of_iso_Icc hcd hX hq
      (ι := fun x ↦ (⟨a, ⟨le_rfl, hab⟩⟩, x)) (proj := Prod.snd)
      (Isometry.of_dist_eq fun _ _ ↦ by simp [Prod.dist_eq])
      (Isometry.of_dist_eq fun u v ↦ by
        have hu : u.1.1 = a := (u.1.2.1.antisymm (hab_eq ▸ u.1.2.2)).symm
        have hv : v.1.1 = a := (v.1.2.1.antisymm (hab_eq ▸ v.1.2.2)).symm
        simp [Prod.dist_eq, Subtype.dist_eq, hu, hv])
      fun u ↦ Prod.ext (Subtype.ext (u.1.2.1.antisymm (hab_eq ▸ u.1.2.2))) rfl

/-- Canonical Hölder-continuous modification on `Set.Icc a b × Set.Icc c d` (`a ≤ b`, `c ≤ d`)
associated with `hX : IsAEKolmogorovProcess X P p q M` for `2 < q`. -/
noncomputable def IsAEKolmogorovProcess.holderModificationRect
    {a b c d : ℝ} {X : (Icc a b × Icc c d) → Ω → E}
    (hab : a ≤ b) (hcd : c ≤ d) (hX : IsAEKolmogorovProcess X P p q M) (hq : 2 < q) :
    (Icc a b × Icc c d) → Ω → E :=
  (hX.exists_holderModification_rect hab hcd hq).choose

/-- `hX.holderModificationRect hab hcd hq` is a `P`-modification of `X` on
`Set.Icc a b × Set.Icc c d`. -/
theorem IsAEKolmogorovProcess.isModification_holderModificationRect
    {a b c d : ℝ} {X : (Icc a b × Icc c d) → Ω → E}
    (hab : a ≤ b) (hcd : c ≤ d) (hX : IsAEKolmogorovProcess X P p q M) (hq : 2 < q) :
    IsModification P X (hX.holderModificationRect hab hcd hq) :=
  (hX.exists_holderModification_rect hab hcd hq).choose_spec.1

/-- Every sample path of `hX.holderModificationRect hab hcd hq` is continuous on
`Set.Icc a b × Set.Icc c d`. -/
theorem IsAEKolmogorovProcess.continuous_holderModificationRect
    {a b c d : ℝ} {X : (Icc a b × Icc c d) → Ω → E}
    (hab : a ≤ b) (hcd : c ≤ d) (hX : IsAEKolmogorovProcess X P p q M) (hq : 2 < q) (ω : Ω) :
    Continuous (hX.holderModificationRect hab hcd hq · ω) :=
  (hX.exists_holderModification_rect hab hcd hq).choose_spec.2.1 ω

/-- Every sample path of `hX.holderModificationRect hab hcd hq` is globally `γ`-Hölder on
`Set.Icc a b × Set.Icc c d` for every `0 < γ < (q - 2) / p`. -/
theorem IsAEKolmogorovProcess.memHolder_holderModificationRect
    {a b c d : ℝ} {X : (Icc a b × Icc c d) → Ω → E}
    (hab : a ≤ b) (hcd : c ≤ d) (hX : IsAEKolmogorovProcess X P p q M) (hq : 2 < q) (ω : Ω)
    {γ : ℝ≥0} (hγ₀ : 0 < (γ : ℝ)) (hγ : (γ : ℝ) < (q - 2) / p) :
    MemHolder γ (hX.holderModificationRect hab hcd hq · ω) :=
  (hX.exists_holderModification_rect hab hcd hq).choose_spec.2.2.1 ω γ hγ₀ hγ

/-- Uniqueness of continuous modifications on `Set.Icc a b × Set.Icc c d` up to
`Indistinguishable P`. -/
theorem IsAEKolmogorovProcess.indistinguishable_holderModificationRect
    {a b c d : ℝ} {X : (Icc a b × Icc c d) → Ω → E}
    (hab : a ≤ b) (hcd : c ≤ d) (hX : IsAEKolmogorovProcess X P p q M) (hq : 2 < q)
    {Y : (Icc a b × Icc c d) → Ω → E} (hY_mod : IsModification P X Y)
    (hY_cont : ∀ᵐ ω ∂P, Continuous (Y · ω)) :
    Y ≡ᵐ[P] hX.holderModificationRect hab hcd hq :=
  (hX.exists_holderModification_rect hab hcd hq).choose_spec.2.2.2 Y hY_mod hY_cont

end CompactRectModification

/-! ### Global patching on the strip `[0, T] × ℝ` -/

section GlobalStripModification

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [MetricSpace E] [CompleteSpace E] [Nonempty E]

/-- **Global Jointly Continuous and Locally Hölder Modification on `Set.Icc 0 T × ℝ`**:
if `X : (Set.Icc 0 T × ℝ) → Ω → E` (`0 ≤ T`) satisfies the almost-everywhere Kolmogorov condition
on every compact rectangle `Set.Icc 0 T × Set.Icc (-R) R` (`R : ℕ`, `1 ≤ R`) with fixed exponents
`p > 0`, `q > 2`, and local constant `M_R : ℝ≥0`, then `X` admits a `P`-modification `Y` whose
sample paths are everywhere jointly continuous on `Set.Icc 0 T × ℝ`, everywhere `γ`-Hölder on
`Set.univ ×ˢ Set.Icc (-R) R` for every `R ≥ 0` and `0 < γ < (q - 2) / p` (hence locally
`γ`-Hölder), and unique up to `Indistinguishable P`. -/
theorem exists_locallyHolder_modification_Icc_prod_real
    {T p q : ℝ} (hT : 0 ≤ T) (hq : 2 < q) {X : (Icc 0 T × ℝ) → Ω → E}
    (hX : ∀ R : ℕ, 1 ≤ R →
      ∃ M_R : ℝ≥0, IsAEKolmogorovProcess
        (fun u : Icc 0 T × Icc (-(R : ℝ)) (R : ℝ) ↦ X (u.1, u.2.1)) P p q M_R) :
    ∃ Y : (Icc 0 T × ℝ) → Ω → E,
      IsModification P X Y ∧
      (∀ ω, Continuous (Y · ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (q - 2) / p →
        ∀ R : ℝ, 0 ≤ R → MemHolderOn γ (Y · ω) (univ ×ˢ Icc (-R) R)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (q - 2) / p → MemHolderLocally γ (Y · ω)) ∧
      (∀ Z : (Icc 0 T × ℝ) → Ω → E, IsModification P X Z →
        (∀ᵐ ω ∂P, Continuous (Z · ω)) → Z ≡ᵐ[P] Y) := by
  classical
  have hstage (k : ℕ) :
      ∃ Yk : (Icc 0 T × Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ)) → Ω → E,
        IsModification P (fun u : Icc 0 T × Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) ↦
          X (u.1, u.2.1)) Yk ∧
        (∀ ω, Continuous (Yk · ω)) ∧
        (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (q - 2) / p → MemHolder γ (Yk · ω)) := by
    obtain ⟨M_k, hXk⟩ := hX (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    have hcd : (-((k + 1 : ℕ) : ℝ)) ≤ ((k + 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
      linarith
    obtain ⟨Yk, hmod, hcont, hhold, _⟩ := hXk.exists_holderModification_rect hT hcd hq
    exact ⟨Yk, hmod, hcont, hhold⟩
  choose Yk hYk_mod hYk_cont hYk_hold using hstage
  let Coh : Ω → Prop := fun ω ↦ ∀ k m : ℕ, ∀ hkm : k ≤ m,
    ∀ (t : Icc 0 T) (x : ℝ) (hx : x ∈ Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ)),
      Yk k (t, ⟨x, hx⟩) ω = Yk m (t, ⟨x,
        ⟨(neg_le_neg (by exact_mod_cast Nat.add_le_add_right hkm 1)).trans hx.1,
          hx.2.trans (by exact_mod_cast Nat.add_le_add_right hkm 1)⟩⟩) ω
  have hcompat_all : ∀ᵐ ω ∂P, Coh ω :=
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun hkm ↦ by
      let incl : (Icc 0 T × Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ)) →
          (Icc 0 T × Icc (-((m + 1 : ℕ) : ℝ)) ((m + 1 : ℕ) : ℝ)) :=
        fun u ↦ (u.1, ⟨u.2.1,
          ⟨(neg_le_neg (by exact_mod_cast Nat.add_le_add_right hkm 1)).trans u.2.2.1,
            u.2.2.2.trans (by exact_mod_cast Nat.add_le_add_right hkm 1)⟩⟩)
      have hincl_cont : Continuous incl :=
        Continuous.prodMk continuous_fst
          (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _)
      have hmod_km := (hYk_mod k).symm.trans ((hYk_mod m).reindex incl)
      filter_upwards [hmod_km.indistinguishable_of_continuous (.of_forall (hYk_cont k))
        (.of_forall fun ω ↦ (hYk_cont m ω).comp hincl_cont)] with ω hω t x hx
      exact hω (t, ⟨x, hx⟩)
  have hmem_ceil (x : ℝ) : x ∈ Icc (-((⌈|x|⌉₊ + 1 : ℕ) : ℝ)) ((⌈|x|⌉₊ + 1 : ℕ) : ℝ) :=
    abs_le.mp <| (Nat.le_ceil |x|).trans (by exact_mod_cast Nat.le_succ ⌈|x|⌉₊)
  let x₀ : E := Classical.arbitrary E
  let Y : (Icc 0 T × ℝ) → Ω → E := fun u ω ↦
    if Coh ω then Yk ⌈|u.2|⌉₊ (u.1, ⟨u.2, hmem_ceil u.2⟩) ω else x₀
  have hY_eq_stage (ω : Ω) (hω : Coh ω) (N : ℕ) (t : Icc 0 T) (x : ℝ)
      (hx : x ∈ Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ)) :
      Y (t, x) ω = Yk N (t, ⟨x, hx⟩) ω := by
    simp only [Y, ite_eq_left hω]
    rcases le_total ⌈|x|⌉₊ N with hle | hge
    · exact hω ⌈|x|⌉₊ N hle t x (hmem_ceil x)
    · exact (hω N ⌈|x|⌉₊ hge t x hx).symm
  have hY_hold (ω : Ω) (γ : ℝ≥0) (hγ₀ : 0 < (γ : ℝ)) (hγ : (γ : ℝ) < (q - 2) / p)
      (R : ℝ) (hR : 0 ≤ R) : MemHolderOn γ (Y · ω) (univ ×ˢ Icc (-R) R) := by
    by_cases hω : Coh ω
    · let N : ℕ := ⌈R⌉₊
      have hRN : R ≤ ((N + 1 : ℕ) : ℝ) := (Nat.le_ceil R).trans (by exact_mod_cast Nat.le_succ N)
      obtain ⟨C, hC⟩ := hYk_hold N ω γ hγ₀ hγ
      refine ⟨C, fun u hu v hv ↦ ?_⟩
      have huN : u.2 ∈ Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ) :=
        ⟨(neg_le_neg hRN).trans hu.2.1, hu.2.2.trans hRN⟩
      have hvN : v.2 ∈ Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ) :=
        ⟨(neg_le_neg hRN).trans hv.2.1, hv.2.2.trans hRN⟩
      change edist (Y u ω) (Y v ω) ≤ (C : ℝ≥0∞) * edist u v ^ (γ : ℝ)
      rw [hY_eq_stage ω hω N u.1 u.2 huN, hY_eq_stage ω hω N v.1 v.2 hvN]
      exact hC (u.1, ⟨u.2, huN⟩) (v.1, ⟨v.2, hvN⟩)
    · rw [show (Y · ω) = fun _ ↦ x₀ from funext fun u ↦ by simp only [Y, ite_eq_right hω]]
      exact ⟨0, (HolderWith.const (C := 0)).holderOnWith _⟩
  have hY_loc (ω : Ω) (γ : ℝ≥0) (hγ₀ : 0 < (γ : ℝ)) (hγ : (γ : ℝ) < (q - 2) / p) :
      MemHolderLocally γ (Y · ω) := fun u ↦
    let R : ℝ := |u.2| + 1
    ⟨univ ×ˢ Icc (-R) R, mem_of_superset
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds
        ⟨trivial, by dsimp only [R]; linarith [neg_abs_le u.2],
          by dsimp only [R]; linarith [le_abs_self u.2]⟩)
      (prod_mono Subset.rfl Ioo_subset_Icc_self), hY_hold ω γ hγ₀ hγ R (by positivity)⟩
  have hY_cont (ω : Ω) : Continuous (Y · ω) := by
    obtain ⟨_, hX1⟩ := hX 1 le_rfl
    have hpos := kolmogorovRectSeqExp_pos hX1.p_pos hq 0
    exact (hY_loc ω (kolmogorovRectSeqExp p q 0) (NNReal.coe_pos.mpr hpos)
      (coe_kolmogorovRectSeqExp_lt hX1.p_pos hq 0)).continuous hpos
  have hY_mod : IsModification P X Y := isModification_iff.mpr fun u ↦ by
    filter_upwards [hYk_mod ⌈|u.2|⌉₊ (u.1, ⟨u.2, hmem_ceil u.2⟩), hcompat_all] with ω hω_mod hω_coh
    simpa only [Y, ite_eq_left hω_coh] using hω_mod
  exact ⟨Y, hY_mod, hY_cont, hY_hold, hY_loc,
    fun _ hZ hZc ↦ (hZ.symm.trans hY_mod).indistinguishable_of_continuous hZc (.of_forall hY_cont)⟩

/-- **Global Jointly Continuous Modification on `[0, T] × ℝ` (curried form)**:
given `T ≥ 0` and a two-parameter process `X : ℝ → ℝ → Ω → E` into a complete nonempty metric space
satisfying the almost-everywhere Kolmogorov condition on every compact rectangle
`Set.Icc 0 T × Set.Icc (-R) R` (`R : ℕ`, `1 ≤ R`) with fixed exponents `p > 0` and `q > 2`, there
exists `Y : ℝ → ℝ → Ω → E` agreeing with `X` coordinatewise `P`-a.e. on `[0, T] × ℝ`, with
everywhere jointly continuous sample paths on `[0, T] × ℝ` that are `γ`-Hölder on every compact
rectangle `[0, T] × [-R, R]` (`0 < γ < (q - 2) / p`), unique up to indistinguishability on
`[0, T] × ℝ`. -/
theorem exists_continuous_modification_Icc_prod_real
    {T p q : ℝ} (hT : 0 ≤ T) (hq : 2 < q) {X : ℝ → ℝ → Ω → E}
    (hX : ∀ R : ℕ, 1 ≤ R →
      ∃ M_R : ℝ≥0, IsAEKolmogorovProcess
        (fun u : Icc 0 T × Icc (-(R : ℝ)) (R : ℝ) ↦ X u.1.1 u.2.1) P p q M_R) :
    ∃ Y : ℝ → ℝ → Ω → E,
      (∀ t ∈ Icc 0 T, ∀ x : ℝ, (fun ω ↦ X t x ω) =ᵐ[P] (fun ω ↦ Y t x ω)) ∧
      (∀ ω, ContinuousOn (fun u : ℝ × ℝ ↦ Y u.1 u.2 ω) (Icc 0 T ×ˢ univ)) ∧
      (∀ ω, Continuous (fun u : Icc 0 T × ℝ ↦ Y u.1.1 u.2 ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (q - 2) / p →
        ∀ R : ℝ, 0 ≤ R →
          MemHolderOn γ (fun u : ℝ × ℝ ↦ Y u.1 u.2 ω) (Icc 0 T ×ˢ Icc (-R) R)) ∧
      (∀ Z : ℝ → ℝ → Ω → E,
        (∀ t ∈ Icc 0 T, ∀ x : ℝ, (fun ω ↦ X t x ω) =ᵐ[P] (fun ω ↦ Z t x ω)) →
        (∀ᵐ ω ∂P, ContinuousOn (fun u : ℝ × ℝ ↦ Z u.1 u.2 ω) (Icc 0 T ×ˢ univ)) →
        ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, ∀ x : ℝ, Z t x ω = Y t x ω) := by
  classical
  obtain ⟨Y₀, hY₀_mod, hY₀_cont, hY₀_hold, _, hY₀_uniq⟩ :=
    exists_locallyHolder_modification_Icc_prod_real hT hq
      (X := fun u : Icc 0 T × ℝ ↦ X u.1.1 u.2) hX
  let Y : ℝ → ℝ → Ω → E := fun t x ω ↦
    if ht : t ∈ Icc 0 T then Y₀ (⟨t, ht⟩, x) ω else X t x ω
  have hY_mod : ∀ t ∈ Icc 0 T, ∀ x : ℝ, (fun ω ↦ X t x ω) =ᵐ[P] (fun ω ↦ Y t x ω) :=
    fun t ht x ↦ by
      filter_upwards [hY₀_mod (⟨t, ht⟩, x)] with ω hω
      simpa only [Y, dite_eq_left ht] using hω
  have hY_cont_sub (ω : Ω) : Continuous (fun u : Icc 0 T × ℝ ↦ Y u.1.1 u.2 ω) := by
    have heq : (fun u : Icc 0 T × ℝ ↦ Y u.1.1 u.2 ω) = fun u ↦ Y₀ u ω :=
      funext fun u ↦ by simp only [Y, dite_eq_left u.1.2]
    exact heq ▸ hY₀_cont ω
  have hY_contOn (ω : Ω) : ContinuousOn (fun u : ℝ × ℝ ↦ Y u.1 u.2 ω) (Icc 0 T ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let e : (Icc 0 T ×ˢ (univ : Set ℝ)) → Icc 0 T × ℝ := fun v ↦ (⟨v.1.1, v.2.1⟩, v.1.2)
    have hdom : (Icc 0 T ×ˢ (univ : Set ℝ)).domRestrict (fun u : ℝ × ℝ ↦ Y u.1 u.2 ω) =
        fun v ↦ Y₀ (e v) ω :=
      funext fun v ↦ by simp only [domRestrict_apply, Y, dite_eq_left v.2.1, e]
    rw [hdom]
    exact (hY₀_cont ω).comp (Continuous.prodMk
      (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _)
      (continuous_snd.comp continuous_subtype_val))
  have hY_hold (ω : Ω) (γ : ℝ≥0) (hγ₀ : 0 < (γ : ℝ)) (hγ : (γ : ℝ) < (q - 2) / p)
      (R : ℝ) (hR : 0 ≤ R) :
      MemHolderOn γ (fun u : ℝ × ℝ ↦ Y u.1 u.2 ω) (Icc 0 T ×ˢ Icc (-R) R) := by
    obtain ⟨C, hC⟩ := hY₀_hold ω γ hγ₀ hγ R hR
    refine ⟨C, fun u hu v hv ↦ ?_⟩
    let u' : Icc 0 T × ℝ := (⟨u.1, hu.1⟩, u.2)
    let v' : Icc 0 T × ℝ := (⟨v.1, hv.1⟩, v.2)
    have hed : edist u' v' = edist u v := by simp only [u', v', Prod.edist_eq, Subtype.edist_eq]
    simpa only [Y, dite_eq_left hu.1, dite_eq_left hv.1, hed] using
      hC u' ⟨trivial, hu.2⟩ v' ⟨trivial, hv.2⟩
  refine ⟨Y, hY_mod, hY_contOn, hY_cont_sub, hY_hold, fun Z hZ_mod hZ_cont ↦ ?_⟩
  let Z₀ : (Icc 0 T × ℝ) → Ω → E := fun u ω ↦ Z u.1.1 u.2 ω
  have hZ₀_cont : ∀ᵐ ω ∂P, Continuous (Z₀ · ω) := by
    filter_upwards [hZ_cont] with ω hω
    exact hω.comp_continuous (Continuous.prodMk (continuous_subtype_val.comp continuous_fst)
      continuous_snd) fun u ↦ ⟨u.1.2, trivial⟩
  filter_upwards [hY₀_uniq Z₀ (isModification_iff.mpr fun u ↦ hZ_mod u.1.1 u.1.2 u.2) hZ₀_cont]
    with ω hω t ht x
  simpa only [Z₀, Y, dite_eq_left ht] using hω (⟨t, ht⟩, x)

end GlobalStripModification

/-! ### Real-valued Bochner-moment and anisotropic-moment criteria on `[0, T] × ℝ` -/

section RealMomentCriteria

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma isAEKolmogorovProcess_rect_of_bochner_bound
    {T R p q C : ℝ} (hp : 0 < p) (hq : 0 < q) (hC : 0 ≤ C) {X : ℝ → ℝ → Ω → ℝ}
    (hmeas : ∀ t ∈ Icc 0 T, ∀ x : ℝ, AEStronglyMeasurable (X t x) P)
    (hint : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∀ x₁ ∈ Icc (-R) R, ∀ x₂ ∈ Icc (-R) R,
      Integrable (fun ω ↦ |X t₁ x₁ ω - X t₂ x₂ ω| ^ p) P)
    (hmom : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∀ x₁ ∈ Icc (-R) R, ∀ x₂ ∈ Icc (-R) R,
      ∫ ω, |X t₁ x₁ ω - X t₂ x₂ ω| ^ p ∂P ≤ C * (max |t₁ - t₂| |x₁ - x₂|) ^ q) :
    IsAEKolmogorovProcess
      (fun u : Icc 0 T × Icc (-R) R ↦ X u.1.1 u.2.1) P p q C.toNNReal := by
  let X' : (Icc 0 T × Icc (-R) R) → Ω → ℝ :=
    fun u ↦ (hmeas u.1.1 u.1.2 u.2.1).mk (X u.1.1 u.2.1)
  have hX'_ae (u : Icc 0 T × Icc (-R) R) : X u.1.1 u.2.1 =ᵐ[P] X' u :=
    (hmeas u.1.1 u.1.2 u.2.1).ae_eq_mk
  refine ⟨X', IsKolmogorovProcess.mk_of_secondCountableTopology
    (fun u ↦ (hmeas u.1.1 u.1.2 u.2.1).stronglyMeasurable_mk.measurable) (fun u v ↦ ?_) hp hq,
    hX'_ae⟩
  have hcongr : (fun ω ↦ edist (X' u ω) (X' v ω) ^ p) =ᵐ[P]
      (fun ω ↦ ENNReal.ofReal (|X u.1.1 u.2.1 ω - X v.1.1 v.2.1 ω| ^ p)) := by
    filter_upwards [hX'_ae u, hX'_ae v] with ω hω₁ hω₂
    rw [← hω₁, ← hω₂, edist_dist, Real.dist_eq,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  rw [lintegral_congr_ae hcongr,
    ← ofReal_integral_eq_lintegral_ofReal (hint u.1.1 u.1.2 v.1.1 v.1.2 u.2.1 u.2.2 v.2.1 v.2.2)
      (Eventually.of_forall fun _ ↦ by positivity)]
  have hed : edist u v = ENNReal.ofReal (max |u.1.1 - v.1.1| |u.2.1 - v.2.1|) := by
    rw [edist_dist, Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
  rw [hed, ENNReal.ofReal_rpow_of_nonneg (le_max_of_le_left (abs_nonneg _)) hq.le,
    ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal C hC, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (hmom u.1.1 u.1.2 v.1.1 v.1.2 u.2.1 u.2.2 v.2.1 v.2.2)

/-- **Real-Valued Bochner-Moment Criterion on `[0, T] × ℝ`**:
if `X : ℝ → ℝ → Ω → ℝ` is coordinatewise `AEStronglyMeasurable` on `[0, T] × ℝ` (`0 ≤ T`) and on
every compact rectangle `[0, T] × [-R, R]` (`R : ℕ`, `1 ≤ R`) the `p`-th increment moments
`∫ ω, |X t₁ x₁ ω - X t₂ x₂ ω| ^ p ∂P` are integrable and bounded by
`C * (max |t₁ - t₂| |x₁ - x₂|) ^ q` with `0 < p` and `2 < q`, then `X` admits a jointly continuous
modification `Y : ℝ → ℝ → Ω → ℝ` on `[0, T] × ℝ` that is `γ`-Hölder on every `[0, T] × [-R, R]`
for all `0 < γ < (q - 2) / p` and unique up to indistinguishability. -/
theorem exists_continuous_modification_Icc_prod_real_of_moment_bound
    {T p q : ℝ} (hT : 0 ≤ T) (hp : 0 < p) (hq : 2 < q) {X : ℝ → ℝ → Ω → ℝ}
    (hmeas : ∀ t ∈ Icc 0 T, ∀ x : ℝ, AEStronglyMeasurable (X t x) P)
    (hint : ∀ R : ℕ, 1 ≤ R → ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
      ∀ x₁ ∈ Icc (-(R : ℝ)) R, ∀ x₂ ∈ Icc (-(R : ℝ)) R,
        Integrable (fun ω ↦ |X t₁ x₁ ω - X t₂ x₂ ω| ^ p) P)
    (hmom : ∀ R : ℕ, 1 ≤ R → ∃ C : ℝ, 0 ≤ C ∧ ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
      ∀ x₁ ∈ Icc (-(R : ℝ)) R, ∀ x₂ ∈ Icc (-(R : ℝ)) R,
        ∫ ω, |X t₁ x₁ ω - X t₂ x₂ ω| ^ p ∂P ≤ C * (max |t₁ - t₂| |x₁ - x₂|) ^ q) :
    ∃ Y : ℝ → ℝ → Ω → ℝ,
      (∀ t ∈ Icc 0 T, ∀ x : ℝ, (fun ω ↦ X t x ω) =ᵐ[P] (fun ω ↦ Y t x ω)) ∧
      (∀ ω, ContinuousOn (fun u : ℝ × ℝ ↦ Y u.1 u.2 ω) (Icc 0 T ×ˢ univ)) ∧
      (∀ ω, Continuous (fun u : Icc 0 T × ℝ ↦ Y u.1.1 u.2 ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (q - 2) / p →
        ∀ R : ℝ, 0 ≤ R →
          MemHolderOn γ (fun u : ℝ × ℝ ↦ Y u.1 u.2 ω) (Icc 0 T ×ˢ Icc (-R) R)) ∧
      (∀ Z : ℝ → ℝ → Ω → ℝ,
        (∀ t ∈ Icc 0 T, ∀ x : ℝ, (fun ω ↦ X t x ω) =ᵐ[P] (fun ω ↦ Z t x ω)) →
        (∀ᵐ ω ∂P, ContinuousOn (fun u : ℝ × ℝ ↦ Z u.1 u.2 ω) (Icc 0 T ×ˢ univ)) →
        ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, ∀ x : ℝ, Z t x ω = Y t x ω) :=
  exists_continuous_modification_Icc_prod_real hT hq fun R hR ↦ by
    obtain ⟨C, hC, hbound⟩ := hmom R hR
    exact ⟨C.toNNReal, isAEKolmogorovProcess_rect_of_bochner_bound hp (by linarith) hC hmeas
      (hint R hR) hbound⟩

/-- **Anisotropic Bochner-Moment Criterion on `[0, T] × ℝ`**:
if `X : ℝ → ℝ → Ω → ℝ` is coordinatewise `AEStronglyMeasurable` on `[0, T] × ℝ` (`0 ≤ T`) and on
every compact rectangle `[0, T] × [-R, R]` (`R : ℕ`, `1 ≤ R`) the `p`-th increment moments are
integrable and bounded by `C * (|t₁ - t₂| ^ q₁ + |x₁ - x₂| ^ q₂)` with `0 < p`, `2 < q₁`, and
`2 < q₂`, then `X` admits a jointly continuous modification `Y : ℝ → ℝ → Ω → ℝ` on `[0, T] × ℝ`
that is `γ`-Hölder on every `[0, T] × [-R, R]` for all `0 < γ < (min q₁ q₂ - 2) / p` and unique
up to indistinguishability. -/
theorem exists_continuous_modification_Icc_prod_real_of_anisotropic_moment_bound
    {T p q₁ q₂ : ℝ} (hT : 0 ≤ T) (hp : 0 < p) (hq₁ : 2 < q₁) (hq₂ : 2 < q₂)
    {X : ℝ → ℝ → Ω → ℝ}
    (hmeas : ∀ t ∈ Icc 0 T, ∀ x : ℝ, AEStronglyMeasurable (X t x) P)
    (hint : ∀ R : ℕ, 1 ≤ R → ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
      ∀ x₁ ∈ Icc (-(R : ℝ)) R, ∀ x₂ ∈ Icc (-(R : ℝ)) R,
        Integrable (fun ω ↦ |X t₁ x₁ ω - X t₂ x₂ ω| ^ p) P)
    (hmom : ∀ R : ℕ, 1 ≤ R → ∃ C : ℝ, 0 ≤ C ∧ ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
      ∀ x₁ ∈ Icc (-(R : ℝ)) R, ∀ x₂ ∈ Icc (-(R : ℝ)) R,
        ∫ ω, |X t₁ x₁ ω - X t₂ x₂ ω| ^ p ∂P ≤ C * (|t₁ - t₂| ^ q₁ + |x₁ - x₂| ^ q₂)) :
    ∃ Y : ℝ → ℝ → Ω → ℝ,
      (∀ t ∈ Icc 0 T, ∀ x : ℝ, (fun ω ↦ X t x ω) =ᵐ[P] (fun ω ↦ Y t x ω)) ∧
      (∀ ω, ContinuousOn (fun u : ℝ × ℝ ↦ Y u.1 u.2 ω) (Icc 0 T ×ˢ univ)) ∧
      (∀ ω, Continuous (fun u : Icc 0 T × ℝ ↦ Y u.1.1 u.2 ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (min q₁ q₂ - 2) / p →
        ∀ R : ℝ, 0 ≤ R →
          MemHolderOn γ (fun u : ℝ × ℝ ↦ Y u.1 u.2 ω) (Icc 0 T ×ˢ Icc (-R) R)) ∧
      (∀ Z : ℝ → ℝ → Ω → ℝ,
        (∀ t ∈ Icc 0 T, ∀ x : ℝ, (fun ω ↦ X t x ω) =ᵐ[P] (fun ω ↦ Z t x ω)) →
        (∀ᵐ ω ∂P, ContinuousOn (fun u : ℝ × ℝ ↦ Z u.1 u.2 ω) (Icc 0 T ×ˢ univ)) →
        ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, ∀ x : ℝ, Z t x ω = Y t x ω) := by
  set q := min q₁ q₂; have hq : 2 < q := lt_min hq₁ hq₂
  refine exists_continuous_modification_Icc_prod_real_of_moment_bound hT hp hq hmeas hint
    fun R hR ↦ ?_
  obtain ⟨C, hC, hbound⟩ := hmom R hR
  set D : ℝ := max T (2 * (R : ℝ)); have hD : 0 ≤ D := le_max_of_le_left hT
  refine ⟨C * (D ^ (q₁ - q) + D ^ (q₂ - q)), by positivity,
    fun t₁ ht₁ t₂ ht₂ x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  have hpow_le {u α : ℝ} (hu0 : 0 ≤ u) (huD : u ≤ D) (hα : q ≤ α) :
      u ^ α ≤ D ^ (α - q) * u ^ q := by
    rw [show u ^ α = u ^ (α - q) * u ^ q by
      rw [← Real.rpow_add_of_nonneg hu0 (sub_nonneg.mpr hα) (by linarith), sub_add_cancel]]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hu0 huD (sub_nonneg.mpr hα)) (by positivity)
  have h1 : |t₁ - t₂| ^ q₁ ≤ D ^ (q₁ - q) * (max |t₁ - t₂| |x₁ - x₂|) ^ q :=
    (hpow_le (abs_nonneg _)
      ((abs_sub_le_iff.mpr ⟨by linarith [ht₁.2, ht₂.1], by linarith [ht₂.2, ht₁.1]⟩).trans
        (le_max_left _ _)) (min_le_left _ _)).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) (le_max_left _ _) (by linarith)) (by positivity))
  have h2 : |x₁ - x₂| ^ q₂ ≤ D ^ (q₂ - q) * (max |t₁ - t₂| |x₁ - x₂|) ^ q :=
    (hpow_le (abs_nonneg _)
      ((abs_sub_le_iff.mpr ⟨by linarith [hx₁.2, hx₂.1], by linarith [hx₂.2, hx₁.1]⟩).trans
        (le_max_right _ _)) (min_le_right _ _)).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) (le_max_right _ _) (by linarith)) (by positivity))
  exact (hbound t₁ ht₁ t₂ ht₂ x₁ hx₁ x₂ hx₂).trans <|
    (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC).trans_eq (by ring)

end RealMomentCriteria

end ProbabilityTheory
