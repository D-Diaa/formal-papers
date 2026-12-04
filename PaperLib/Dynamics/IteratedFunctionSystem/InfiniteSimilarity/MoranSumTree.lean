module

public import PaperLib.Dynamics.Ergodic.UniqueErgodicity
public import PaperLib.MeasureTheory.Geometric.PointwiseFrostman
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.UrysohnsLemma

/-!
# Moran Cantor Trees and Irrational-Rotation Equidistribution

This module provides three reusable geometric and dynamical tools proved under standard Lean
axioms:

## Main declarations

- `PaperLib.Dynamics.ofReal_le_dimH_of_moranTree`: Hausdorff dimension lower bound for separated
  variable-branching Moran Cantor trees in `ℝ`, proved by pushing forward an infinite product
  of uniform branching measures and applying the pointwise mass distribution principle
  (`MeasureTheory.ofReal_le_dimH_of_eventually_measure_ball_le_mul`).
- `PaperLib.Dynamics.eventually_card_fract_mem_open_ge`: asymptotic lower bound on the number of
  visits of the fractional-part orbit `k ↦ Int.fract (-(k : ℝ) * θ)` to an open subset
  `U ⊆ (0, 1)` for irrational `θ`, derived from unique ergodicity of irrational circle rotations
  (`AddCircle.tendstoUniformly_cesaro_add_left`).
- `PaperLib.Dynamics.exists_pow_even_div_mem_Ioo`: density of
  `{r₂ ^ (2 * n) / r₁ ^ (2 * m) | m, n : ℕ}` in `(0, ∞)` when `r₁, r₂ ∈ (0, 1)` have irrational
  logarithm ratio `Real.log r₁ / Real.log r₂`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace PaperLib.Dynamics

section MoranTree

private lemma exists_moran_scale {R : ℕ → ℝ} {γ ε : ℝ} {K₀ : ℕ}
    (hγ : 0 < γ) (hR_anti : Antitone R)
    (hR_tendsto : Tendsto R atTop (𝓝 0))
    (hε0 : 0 < ε) (hε_lt : ε < (γ / 2) * R K₀) :
    ∃ K : ℕ, K₀ ≤ K ∧ (γ / 2) * R (K + 1) ≤ ε ∧ ε < (γ / 2) * R K := by
  classical
  have hmul_tendsto : Tendsto (fun k ↦ (γ / 2) * R k) atTop (𝓝 0) := by
    simpa using hR_tendsto.const_mul (γ / 2)
  have hex : ∃ k : ℕ, (γ / 2) * R k ≤ ε := by
    have hev : ∀ᶠ k in atTop, (γ / 2) * R k < ε :=
      hmul_tendsto.eventually (Iio_mem_nhds hε0)
    rcases hev.exists with ⟨k, hk⟩
    exact ⟨k, hk.le⟩
  let m := Nat.find hex
  have hm_le : (γ / 2) * R m ≤ ε := Nat.find_spec hex
  have hK₀_lt_m : K₀ < m := by
    by_contra hle
    push Not at hle
    have hR_ge : R K₀ ≤ R m := hR_anti hle
    have : (γ / 2) * R K₀ ≤ (γ / 2) * R m :=
      mul_le_mul_of_nonneg_left hR_ge (by linarith)
    linarith
  refine ⟨m - 1, by omega, ?_, ?_⟩
  · have hsucc : m - 1 + 1 = m := by omega
    rwa [hsucc]
  · have hlt : m - 1 < m := by omega
    exact lt_of_not_ge (Nat.find_min hex hlt)

/-- Hausdorff dimension lower bound for a separated variable-branching Moran Cantor tree on `ℝ`. -/
theorem ofReal_le_dimH_of_moranTree
    {F : Set ℝ} {N : ℕ → ℕ} (hN : ∀ k, 1 ≤ N k)
    {r : ℕ → ℝ} {rMin rMax : ℝ} (hrMin : 0 < rMin) (hrMax : rMax < 1)
    (hr : ∀ k, rMin ≤ r k ∧ r k ≤ rMax)
    {D γ : ℝ} (hD : 0 < D) (hγ : 0 < γ)
    (piece : (k : ℕ) → (Fin k → ℕ) → Set ℝ)
    (hcomp : ∀ k p, (∀ j : Fin k, p j < N j.1) → IsCompact (piece k p))
    (hne : ∀ k p, (∀ j : Fin k, p j < N j.1) → (piece k p).Nonempty)
    (hroot : piece 0 Fin.elim0 ⊆ F)
    (hnest : ∀ k (p : Fin k → ℕ), (∀ j : Fin k, p j < N j.1) → ∀ a < N k,
      piece (k + 1) (Fin.snoc p a) ⊆ piece k p)
    (hdiam : ∀ k p, (∀ j : Fin k, p j < N j.1) →
      Metric.diam (piece k p) ≤ D * ∏ j ∈ Finset.range k, r j)
    (hsep : ∀ k (p : Fin k → ℕ), (∀ j : Fin k, p j < N j.1) →
      ∀ a < N k, ∀ b < N k, a ≠ b →
      ∀ x ∈ piece (k + 1) (Fin.snoc p a), ∀ y ∈ piece (k + 1) (Fin.snoc p b),
        γ * (∏ j ∈ Finset.range (k + 1), r j) ≤ dist x y)
    {s : ℝ} (hs0 : 0 < s)
    (hbranch : ∃ K₀ : ℕ, ∀ k ≥ K₀,
      (∏ j ∈ Finset.range k, r j) ^ (-s) ≤ ∏ j ∈ Finset.range k, (N j : ℝ)) :
    ENNReal.ofReal s ≤ dimH F := by
  classical
  let R : ℕ → ℝ := fun k ↦ ∏ j ∈ Finset.range k, r j
  have hr_pos : ∀ k, 0 < r k := fun k ↦ lt_of_lt_of_le hrMin (hr k).1
  have hr_lt_one : ∀ k, r k < 1 := fun k ↦ lt_of_le_of_lt (hr k).2 hrMax
  have hrMax_pos : 0 < rMax := lt_of_lt_of_le hrMin ((hr 0).1.trans (hr 0).2)
  have hR_pos : ∀ k, 0 < R k := fun k ↦ Finset.prod_pos fun j _ ↦ hr_pos j
  have hR_succ : ∀ k, R (k + 1) = R k * r k := fun k ↦ Finset.prod_range_succ r k
  have hR_le_pow : ∀ k, R k ≤ rMax ^ k := fun k ↦ by
    induction k with
    | zero => simp [R]
    | succ k ih =>
      rw [hR_succ, pow_succ]
      exact mul_le_mul ih (hr k).2 (hr_pos k).le (pow_nonneg hrMax_pos.le k)
  have hR_anti : Antitone R := antitone_nat_of_succ_le fun k ↦ by
    rw [hR_succ]
    exact mul_le_of_le_one_right (hR_pos k).le (hr_lt_one k).le
  have hpow_tendsto : Tendsto (fun k : ℕ ↦ rMax ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hrMax_pos.le hrMax
  have hR_tendsto : Tendsto R atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (hR_pos k).le) hR_le_pow hpow_tendsto
  -- Build the coding space Ω = Π k, Fin (N k) and the uniform infinite product measure ν.
  let Ω := ∀ k : ℕ, Fin (N k)
  let νk : (k : ℕ) → Measure (Fin (N k)) := fun k ↦ (N k : ℝ≥0∞)⁻¹ • Measure.count
  have hνk_prob : ∀ k, IsProbabilityMeasure (νk k) := fun k ↦ by
    refine ⟨?_⟩
    have hN0 : (N k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hN k; omega)
    have hNtop : (N k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (N k)
    simp [νk, Measure.count_apply_finite _ Set.finite_univ, ENNReal.inv_mul_cancel hN0 hNtop]
  let ν : Measure Ω := Measure.infinitePi νk
  -- Prefix words and nesting along infinite branches.
  let pref : Ω → (k : ℕ) → (Fin k → ℕ) := fun ω k j ↦ (ω j.1).1
  have hpref : ∀ ω k (j : Fin k), pref ω k j < N j.1 := fun ω _ j ↦ (ω j.1).2
  have hpref_zero : ∀ ω, pref ω 0 = Fin.elim0 := fun ω ↦ by
    funext j; exact Fin.elim0 j
  have hpref_succ : ∀ ω k, pref ω (k + 1) = Fin.snoc (pref ω k) (ω k).1 := fun ω k ↦ by
    funext j
    refine Fin.lastCases ?_ ?_ j
    · simp [pref]
    · intro i
      simp [pref]
  have hpiece_anti : ∀ ω {m n : ℕ}, m ≤ n → piece n (pref ω n) ⊆ piece m (pref ω m) := by
    intro ω m n hmn
    induction hmn with
    | refl => exact Subset.rfl
    | step hle ih =>
      rename_i k
      refine Subset.trans ?_ ih
      rw [hpref_succ]
      exact hnest k (pref ω k) (hpref ω k) (ω k).1 (ω k).2
  -- Pick a point in each level piece and take the limit map π : Ω → ℝ.
  let pt : Ω → ℕ → ℝ := fun ω k ↦ (hne k (pref ω k) (hpref ω k)).choose
  have hpt_mem : ∀ ω k, pt ω k ∈ piece k (pref ω k) :=
    fun ω k ↦ (hne k (pref ω k) (hpref ω k)).choose_spec
  have hpt_cauchy : ∀ ω, CauchySeq (pt ω) := fun ω ↦ by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hDpow : Tendsto (fun k : ℕ ↦ D * rMax ^ k) atTop (𝓝 0) := by
      simpa using hpow_tendsto.const_mul D
    rcases (hDpow.eventually (Iio_mem_nhds hε)).exists with ⟨M, hM⟩
    refine ⟨M, fun m hm n hn ↦ ?_⟩
    have hptm : pt ω m ∈ piece M (pref ω M) := hpiece_anti ω hm (hpt_mem ω m)
    have hptn : pt ω n ∈ piece M (pref ω M) := hpiece_anti ω hn (hpt_mem ω n)
    have hbd : Bornology.IsBounded (piece M (pref ω M)) :=
      (hcomp M (pref ω M) (hpref ω M)).isBounded
    calc dist (pt ω m) (pt ω n)
        ≤ Metric.diam (piece M (pref ω M)) := Metric.dist_le_diam_of_mem hbd hptm hptn
      _ ≤ D * R M := hdiam M (pref ω M) (hpref ω M)
      _ ≤ D * rMax ^ M := mul_le_mul_of_nonneg_left (hR_le_pow M) hD.le
      _ < ε := hM
  let π : Ω → ℝ := fun ω ↦ limUnder atTop (pt ω)
  have hpt_tendsto : ∀ ω, Tendsto (pt ω) atTop (𝓝 (π ω)) := fun ω ↦
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hpt_cauchy ω))
  have hπ_mem_piece : ∀ ω k, π ω ∈ piece k (pref ω k) := fun ω k ↦ by
    have hcl : IsClosed (piece k (pref ω k)) := (hcomp k (pref ω k) (hpref ω k)).isClosed
    refine hcl.mem_of_tendsto (hpt_tendsto ω) ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    exact hpiece_anti ω hn (hpt_mem ω n)
  have hπ_range_sub : Set.range π ⊆ F := by
    rintro _ ⟨ω, rfl⟩
    have h0 : π ω ∈ piece 0 Fin.elim0 := by
      simpa [hpref_zero ω] using hπ_mem_piece ω 0
    exact hroot h0
  have hπ_cont : Continuous π := by
    rw [continuous_iff_continuousAt]
    intro ω
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hDpow : Tendsto (fun k : ℕ ↦ D * rMax ^ k) atTop (𝓝 0) := by
      simpa using hpow_tendsto.const_mul D
    rcases (hDpow.eventually (Iio_mem_nhds hε)).exists with ⟨k, hk⟩
    let U : Set Ω := ⋂ j : Fin k, (fun ω' : Ω ↦ ω' j.1) ⁻¹' {ω j.1}
    have hU_open : IsOpen U := isOpen_iInter_of_finite fun j ↦
      (isOpen_discrete _).preimage (continuous_apply j.1)
    have hωU : ω ∈ U := by
      simp [U]
    filter_upwards [hU_open.mem_nhds hωU] with ω' hω'
    have hpref_eq : pref ω' k = pref ω k := by
      funext j
      have hj : ω' j.1 = ω j.1 := by simpa [U] using Set.mem_iInter.mp hω' j
      simp [pref, hj]
    have hmem1 : π ω' ∈ piece k (pref ω k) := by
      rw [← hpref_eq]; exact hπ_mem_piece ω' k
    have hmem2 : π ω ∈ piece k (pref ω k) := hπ_mem_piece ω k
    have hbd : Bornology.IsBounded (piece k (pref ω k)) :=
      (hcomp k (pref ω k) (hpref ω k)).isBounded
    calc dist (π ω') (π ω)
        ≤ Metric.diam (piece k (pref ω k)) := Metric.dist_le_diam_of_mem hbd hmem1 hmem2
      _ ≤ D * R k := hdiam k (pref ω k) (hpref ω k)
      _ ≤ D * rMax ^ k := mul_le_mul_of_nonneg_left (hR_le_pow k) hD.le
      _ < ε := hk
  -- Push ν forward along π and check mass on range π.
  let μ : Measure ℝ := ν.map π
  have hrange_compact : IsCompact (Set.range π) := by
    rw [← Set.image_univ]
    exact isCompact_univ.image hπ_cont
  have hμ_range : μ (Set.range π) ≠ 0 := by
    rw [Measure.map_apply hπ_cont.measurable hrange_compact.measurableSet]
    have hpre : π ⁻¹' Set.range π = Set.univ := by
      ext ω; simp
    rw [hpre, measure_univ]
    exact one_ne_zero
  -- Pointwise ball-measure Frostman bound on Set.range π.
  rcases hbranch with ⟨K₀, hK₀⟩
  let C : ℝ := (2 / (γ * rMin)) ^ s
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (div_pos two_pos (mul_pos hγ hrMin)) s
  have hball : ∀ x ∈ Set.range π, ∃ C' > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      μ (Metric.ball x ε) ≤ ENNReal.ofReal (C' * ε ^ s) := by
    rintro x ⟨ω₀, rfl⟩
    refine ⟨C, hC_pos, ?_⟩
    have hε₀ : 0 < (γ / 2) * R K₀ := mul_pos (half_pos hγ) (hR_pos K₀)
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    rcases exists_moran_scale hγ hR_anti hR_tendsto hε.1 hε.2 with
      ⟨K, hK₀K, hε_ge, hε_lt⟩
    -- Any ω with π ω ∈ ball (π ω₀) ε must agree with ω₀ on the first K coordinates.
    let S : Set (∀ i : Finset.range K, Fin (N i.1)) :=
      Set.univ.pi fun i ↦ ({ω₀ i.1} : Set (Fin (N i.1)))
    have hsub : π ⁻¹' Metric.ball (π ω₀) ε ⊆ MeasureTheory.cylinder (Finset.range K) S := by
      intro ω hω ⟨i, hi⟩ _
      change ω i = ω₀ i
      rw [Finset.mem_range] at hi
      by_contra hne_i
      have hex_diff : ∃ j : ℕ, j < K ∧ ω j ≠ ω₀ j := ⟨i, hi, hne_i⟩
      let j := Nat.find hex_diff
      have hj_spec : j < K ∧ ω j ≠ ω₀ j := Nat.find_spec hex_diff
      have hj_eq : ∀ t < j, ω t = ω₀ t := fun t ht ↦ by
        by_contra hne_t
        exact Nat.find_min hex_diff ht ⟨lt_trans ht hj_spec.1, hne_t⟩
      have hpref_j : pref ω j = pref ω₀ j := by
        funext t
        simp [pref, hj_eq t.1 t.2]
      have hmem1 : π ω ∈ piece (j + 1) (Fin.snoc (pref ω₀ j) (ω j).1) := by
        rw [← hpref_j, ← hpref_succ]
        exact hπ_mem_piece ω (j + 1)
      have hmem2 : π ω₀ ∈ piece (j + 1) (Fin.snoc (pref ω₀ j) (ω₀ j).1) := by
        rw [← hpref_succ]
        exact hπ_mem_piece ω₀ (j + 1)
      have hval_ne : (ω j).1 ≠ (ω₀ j).1 := Fin.val_ne_of_ne hj_spec.2
      have hdist_ge : γ * R (j + 1) ≤ dist (π ω) (π ω₀) :=
        hsep j (pref ω₀ j) (hpref ω₀ j) (ω j).1 (ω j).2 (ω₀ j).1 (ω₀ j).2 hval_ne
          (π ω) hmem1 (π ω₀) hmem2
      have hRK_le : R K ≤ R (j + 1) := hR_anti hj_spec.1
      have hdist_lt : dist (π ω) (π ω₀) < ε := hω
      have hdist_RK : γ * R K ≤ dist (π ω) (π ω₀) :=
        le_trans (mul_le_mul_of_nonneg_left hRK_le hγ.le) hdist_ge
      have hγRK : 0 < γ * R K := mul_pos hγ (hR_pos K)
      linarith
    have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ MeasurableSet.of_discrete
    have hμ_le_cyl : μ (Metric.ball (π ω₀) ε) ≤
        (∏ j ∈ Finset.range K, (N j : ℝ≥0∞))⁻¹ := by
      rw [Measure.map_apply hπ_cont.measurable Metric.isOpen_ball.measurableSet]
      calc ν (π ⁻¹' Metric.ball (π ω₀) ε)
          ≤ ν (MeasureTheory.cylinder (Finset.range K) S) := measure_mono hsub
        _ = Measure.pi (fun i : Finset.range K ↦ νk i.1) S :=
            Measure.infinitePi_cylinder νk hS_meas
        _ = ∏ i : Finset.range K, νk i.1 {ω₀ i.1} := Measure.pi_pi _ _
        _ = ∏ j ∈ Finset.range K, νk j {ω₀ j} :=
            Finset.prod_coe_sort (Finset.range K) (fun j ↦ νk j {ω₀ j})
        _ = ∏ j ∈ Finset.range K, (N j : ℝ≥0∞)⁻¹ := by
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            simp [νk]
        _ = (∏ j ∈ Finset.range K, (N j : ℝ≥0∞))⁻¹ := by
            rw [ENNReal.prod_inv_distrib fun _ _ j _ _ ↦ Or.inr (ENNReal.natCast_ne_top (N j))]
    have hRK_rpow_pos : 0 < R K ^ (-s) := Real.rpow_pos_of_pos (hR_pos K) (-s)
    have hbranch_K : R K ^ (-s) ≤ ∏ j ∈ Finset.range K, (N j : ℝ) := hK₀ K hK₀K
    have hinv_le : (∏ j ∈ Finset.range K, (N j : ℝ≥0∞))⁻¹ ≤ ENNReal.ofReal (R K ^ s) := by
      have hcast : (∏ j ∈ Finset.range K, (N j : ℝ≥0∞)) =
          ENNReal.ofReal (∏ j ∈ Finset.range K, (N j : ℝ)) := by
        rw [ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ Nat.cast_nonneg _)]
        simp
      rw [hcast]
      calc (ENNReal.ofReal (∏ j ∈ Finset.range K, (N j : ℝ)))⁻¹
          ≤ (ENNReal.ofReal (R K ^ (-s)))⁻¹ :=
            ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hbranch_K)
        _ = ENNReal.ofReal ((R K ^ (-s))⁻¹) := (ENNReal.ofReal_inv_of_pos hRK_rpow_pos).symm
        _ = ENNReal.ofReal (R K ^ s) := by
            rw [← Real.rpow_neg (hR_pos K).le, neg_neg]
    have hRK_le_eps : R K ≤ (2 / (γ * rMin)) * ε := by
      have h1 : (γ / 2) * rMin * R K ≤ ε := by
        calc (γ / 2) * rMin * R K
            = (γ / 2) * R K * rMin := by ring
          _ ≤ (γ / 2) * R K * r K :=
              mul_le_mul_of_nonneg_left (hr K).1 (mul_nonneg (half_pos hγ).le (hR_pos K).le)
          _ = (γ / 2) * R (K + 1) := by rw [hR_succ]; ring
          _ ≤ ε := hε_ge
      have hpos : 0 < γ * rMin := mul_pos hγ hrMin
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
      linarith
    have hpow_le : R K ^ s ≤ C * ε ^ s := by
      calc R K ^ s
          ≤ ((2 / (γ * rMin)) * ε) ^ s :=
            Real.rpow_le_rpow (hR_pos K).le hRK_le_eps hs0.le
        _ = C * ε ^ s :=
            Real.mul_rpow (div_nonneg two_pos.le (mul_pos hγ hrMin).le) hε.1.le
    exact hμ_le_cyl.trans (hinv_le.trans (ENNReal.ofReal_le_ofReal hpow_le))
  exact (MeasureTheory.ofReal_le_dimH_of_eventually_measure_ball_le_mul hμ_range hball).trans
    (dimH_mono hπ_range_sub)

end MoranTree

section IrrationalRotation

private lemma addOrderOf_coe_neg_eq_zero {θ : ℝ} (hθ : Irrational θ) :
    addOrderOf ((-θ : ℝ) : AddCircle (1 : ℝ)) = 0 := by
  by_contra hne
  have hpos : 0 < addOrderOf ((-θ : ℝ) : AddCircle (1 : ℝ)) := Nat.pos_of_ne_zero hne
  set n : ℕ := addOrderOf ((-θ : ℝ) : AddCircle (1 : ℝ))
  have hzero : n • ((-θ : ℝ) : AddCircle (1 : ℝ)) = 0 := addOrderOf_nsmul_eq_zero _
  have hcoe : (((n : ℝ) * (-θ) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    simpa [nsmul_eq_mul] using hzero
  rw [AddCircle.coe_eq_zero_iff] at hcoe
  rcases hcoe with ⟨m, hm⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hrat : (((-m : ℚ) / (n : ℚ) : ℚ) : ℝ) = θ := by
    push_cast
    have hm' : (m : ℝ) = (n : ℝ) * (-θ) := by simpa using hm
    field_simp [hn0]
    linarith
  exact hθ ⟨(-m : ℚ) / (n : ℚ), hrat⟩

private lemma continuous_comp_fract_of_eqOn_zero {g : ℝ → ℝ} (hg : Continuous g)
    {δ : ℝ} (hδ0 : 0 < δ)
    (hzero : ∀ x, x ∉ Set.Ioo δ (1 - δ) → g x = 0) :
    Continuous (fun x : ℝ ↦ g (Int.fract x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : Int.fract x = 0
  · let m : ℤ := ⌊x⌋
    have hxm : x = (m : ℝ) := by
      rcases Int.fract_eq_zero_iff.mp hx with ⟨k, rfl⟩
      simp [m]
    have hmem : Set.Ioo ((m : ℝ) - δ) ((m : ℝ) + δ) ∈ 𝓝 x := by
      rw [hxm]
      exact Ioo_mem_nhds (by linarith) (by linarith)
    have hconst : (fun y : ℝ ↦ g (Int.fract y)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hmem] with y hy
      apply hzero
      rintro ⟨h1, h2⟩
      by_cases hmy : (m : ℝ) ≤ y
      · have hfl : ⌊y⌋ = m := Int.floor_eq_iff.mpr ⟨hmy, by linarith [hy.2]⟩
        have hfr : Int.fract y = y - (m : ℝ) := by simp [Int.fract, hfl]
        linarith [hy.2]
      · push Not at hmy
        have hfl : ⌊y⌋ = m - 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hy.1], by
          push_cast; linarith⟩
        have hfr : Int.fract y = y - ((m : ℝ) - 1) := by
          simp [Int.fract, hfl]
        linarith [hy.1]
    exact continuousAt_const.congr hconst.symm
  · have hfr_pos : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm hx)
    have hfr_lt : Int.fract x < 1 := Int.fract_lt_one x
    have hmem : Set.Ioo (⌊x⌋ : ℝ) ((⌊x⌋ : ℝ) + 1) ∈ 𝓝 x := by
      refine Ioo_mem_nhds ?_ ?_
      · linarith [Int.fract_add_floor x]
      · linarith [Int.fract_add_floor x]
    have hloc : (fun y : ℝ ↦ g (Int.fract y)) =ᶠ[𝓝 x] fun y ↦ g (y - (⌊x⌋ : ℝ)) := by
      filter_upwards [hmem] with y hy
      have hfl : ⌊y⌋ = ⌊x⌋ := Int.floor_eq_iff.mpr ⟨hy.1.le, hy.2⟩
      simp [Int.fract, hfl]
    exact (hg.continuousAt.comp (continuous_id.sub continuous_const).continuousAt).congr hloc.symm

/-- Asymptotic lower bound on the visit frequency of the fractional-part orbit of an irrational
rotation to an open subset `U ⊆ (0, 1)`. -/
theorem eventually_card_fract_mem_open_ge
    {θ : ℝ} (hθ : Irrational θ)
    {U : Set ℝ} (hU_open : IsOpen U) (hU_sub : U ⊆ Set.Ioo (0 : ℝ) 1)
    {c c' : ℝ} (hc' : c' < c) (hvol : ENNReal.ofReal c < MeasureTheory.volume U) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀,
      c' * (K : ℝ) ≤
        ((@Finset.filter ℕ (fun k : ℕ ↦ Int.fract (-(k : ℝ) * θ) ∈ U)
          (Classical.decPred _) (Finset.range K)).card : ℝ) := by
  classical
  -- Step 1: Shrink U away from 0 and 1 while preserving volume > ofReal c.
  let A : ℕ → Set ℝ := fun n ↦ U ∩ Set.Ioo (1 / ((n : ℝ) + 5)) (1 - 1 / ((n : ℝ) + 5))
  have hA_mono : Monotone A := by
    intro m n hmn x hx
    refine ⟨hx.1, ?_, ?_⟩
    · have hle : (1 : ℝ) / ((n : ℝ) + 5) ≤ 1 / ((m : ℝ) + 5) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 5)
      linarith [hx.2.1]
    · have hle : (1 : ℝ) / ((n : ℝ) + 5) ≤ 1 / ((m : ℝ) + 5) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 5)
      linarith [hx.2.2]
  have hA_union : (⋃ n : ℕ, A n) = U := by
    ext x
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, hx⟩
      exact hx.1
    · intro hxU
      have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := hU_sub hxU
      have hm_pos : 0 < min x (1 - x) := lt_min hx01.1 (sub_pos.mpr hx01.2)
      rcases exists_nat_one_div_lt hm_pos with ⟨n, hn⟩
      refine Set.mem_iUnion.mpr ⟨n, hxU, ?_, ?_⟩
      · have hle : (1 : ℝ) / ((n : ℝ) + 5) ≤ 1 / ((n : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        have hlt : 1 / ((n : ℝ) + 5) < min x (1 - x) := lt_of_le_of_lt hle hn
        exact lt_of_lt_of_le hlt (min_le_left _ _)
      · have hle : (1 : ℝ) / ((n : ℝ) + 5) ≤ 1 / ((n : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        have hlt : 1 / ((n : ℝ) + 5) < min x (1 - x) := lt_of_le_of_lt hle hn
        have : 1 / ((n : ℝ) + 5) < 1 - x := lt_of_lt_of_le hlt (min_le_right _ _)
        linarith
  have hvol_tendsto : Tendsto (fun n ↦ volume (A n)) atTop (𝓝 (volume U)) := by
    simpa [Function.comp_def, hA_union] using
      MeasureTheory.tendsto_measure_iUnion_atTop (μ := volume) hA_mono
  rcases (hvol_tendsto.eventually (Ioi_mem_nhds hvol)).exists with ⟨n₀, hn₀⟩
  let δ : ℝ := 1 / ((n₀ : ℝ) + 5)
  have hδ0 : 0 < δ := by positivity
  let U' : Set ℝ := A n₀
  have hU'_open : IsOpen U' := hU_open.inter isOpen_Ioo
  have hU'_sub_U : U' ⊆ U := Set.inter_subset_left
  have hU'_sub_Ioo : U' ⊆ Set.Ioo δ (1 - δ) := Set.inter_subset_right
  -- Step 2: Inner regularity gives compact C ⊆ U' with ENNReal.ofReal c < volume C.
  rcases Measure.InnerRegular.innerRegular hU'_open.measurableSet (ENNReal.ofReal c) hn₀ with
    ⟨C, hCU', hC_comp, hC_vol⟩
  -- Step 3: Urysohn's lemma produces a continuous cutoff g : C(ℝ, ℝ) supported in U'.
  rcases exists_continuous_zero_one_of_isClosed hU'_open.isClosed_compl hC_comp.isClosed
      (disjoint_compl_left_iff_subset.mpr hCU') with
    ⟨g, hg0, hg1, hg_range⟩
  have hg_zero_outside : ∀ x, x ∉ Set.Ioo δ (1 - δ) → g x = 0 := fun x hx ↦
    hg0 (fun hxU' ↦ hx (hU'_sub_Ioo hxU'))
  -- Step 4: Periodize g via Int.fract and lift to a continuous function G on AddCircle 1.
  let gPer : ℝ → ℝ := fun x ↦ g (Int.fract x)
  have hgPer_per : Function.Periodic gPer 1 := fun x ↦ by
    simp [gPer, Int.fract_add_one]
  have hgPer_cont : Continuous gPer :=
    continuous_comp_fract_of_eqOn_zero g.continuous hδ0 hg_zero_outside
  have hG_cont : Continuous (hgPer_per.lift : AddCircle (1 : ℝ) → ℝ) :=
    hgPer_cont.quotient_lift _
  let G : C(AddCircle (1 : ℝ), ℝ) := ⟨hgPer_per.lift, hG_cont⟩
  have hG_coe : ∀ x : ℝ, G (x : AddCircle (1 : ℝ)) = g (Int.fract x) := fun _ ↦ rfl
  -- Step 5: Compute the Haar integral of G on AddCircle 1 and bound it below by c.
  have hvol_haar :
      (volume : Measure (AddCircle (1 : ℝ))) = @AddCircle.haarAddCircle (1 : ℝ) _ := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
  have hG_int_eq :
      (∫ y, G y ∂(@AddCircle.haarAddCircle (1 : ℝ) _)) = ∫ t in Set.Ioc (0 : ℝ) 1, g t := by
    rw [← hvol_haar, ← AddCircle.integral_preimage (T := (1 : ℝ)) 0 G]
    simp only [zero_add]
    have hae : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
        G (t : AddCircle (1 : ℝ)) = g t := by
      have hdiff : volume ({(1 : ℝ)} : Set ℝ) = 0 := measure_singleton (1 : ℝ)
      have hmem : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), t ∈ Set.Ioo (0 : ℝ) 1 := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        have hcompl : ({(1 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
          rw [mem_ae_iff, compl_compl]; exact hdiff
        filter_upwards [hcompl] with t ht htIoc
        refine ⟨htIoc.1, lt_of_le_of_ne htIoc.2 ?_⟩
        simpa using ht
      filter_upwards [hmem] with t ht
      rw [hG_coe, Int.fract_eq_self.mpr ⟨ht.1.le, ht.2⟩]
    exact integral_congr_ae hae
  have hC_sub_Ioc : C ⊆ Set.Ioc (0 : ℝ) 1 := fun x hx ↦
    let h := hU_sub (hU'_sub_U (hCU' hx))
    ⟨h.1, h.2.le⟩
  have hg_int_ge : c < ∫ y, G y ∂(@AddCircle.haarAddCircle (1 : ℝ) _) := by
    rw [hG_int_eq]
    have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ (hg_range x).1
    have hg_integrable : IntegrableOn g (Set.Ioc (0 : ℝ) 1) volume :=
      g.continuous.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hstep1 : (∫ t in C, (1 : ℝ)) ≤ ∫ t in Set.Ioc (0 : ℝ) 1, g t := by
      calc (∫ t in C, (1 : ℝ))
          = ∫ t in C, g t :=
            setIntegral_congr_fun hC_comp.measurableSet fun t ht ↦ (hg1 ht).symm
        _ ≤ ∫ t in Set.Ioc (0 : ℝ) 1, g t :=
            setIntegral_mono_set hg_integrable (Eventually.of_forall hg_nonneg)
              (Eventually.of_forall hC_sub_Ioc)
    have hstep2 : (∫ t in C, (1 : ℝ)) = volume.real C := by
      simp [Measure.real]
    have hC_lt_top : volume C ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt (measure_mono hC_sub_Ioc) ?_)
      simp
    have hC_real_pos : 0 < volume.real C :=
      ENNReal.toReal_pos (lt_of_le_of_lt bot_le hC_vol).ne' hC_lt_top
    have hc_lt : c < volume.real C := by
      by_cases hc0 : c ≤ 0
      · linarith
      · push Not at hc0
        have h1 : ENNReal.ofReal c < ENNReal.ofReal (volume.real C) := by
          simpa [Measure.real, ENNReal.ofReal_toReal hC_lt_top] using hC_vol
        exact (ENNReal.ofReal_lt_ofReal_iff hC_real_pos).mp h1
    linarith
  -- Step 6: Apply unique ergodicity of irrational rotation on AddCircle 1 at x = 0.
  let a : AddCircle (1 : ℝ) := ((-θ : ℝ) : AddCircle (1 : ℝ))
  have ha : addOrderOf a = 0 := addOrderOf_coe_neg_eq_zero hθ
  have htend_unif := AddCircle.tendstoUniformly_cesaro_add_left ha G
  have htend0 :
      Tendsto
        (fun K : ℕ ↦ (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, G ((0 : AddCircle (1 : ℝ)) + k • a))
        atTop (𝓝 (∫ y, G y ∂(@AddCircle.haarAddCircle (1 : ℝ) _))) :=
    htend_unif.tendsto_at 0
  have hev : ∀ᶠ K : ℕ in atTop,
      c' < (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, G ((0 : AddCircle (1 : ℝ)) + k • a) :=
    htend0.eventually (Ioi_mem_nhds (lt_trans hc' hg_int_ge))
  rcases Filter.eventually_atTop.mp hev with ⟨K₀, hK₀⟩
  refine ⟨max K₀ 1, fun K hK ↦ ?_⟩
  have hK_ge : K₀ ≤ K := le_trans (le_max_left _ _) hK
  have hK_pos : (0 : ℝ) < (K : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hK))
  have havg :
      c' ≤ (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, G ((0 : AddCircle (1 : ℝ)) + k • a) :=
    (hK₀ K hK_ge).le
  have hsum_le : ∑ k ∈ Finset.range K, G ((0 : AddCircle (1 : ℝ)) + k • a) ≤
      (((Finset.range K).filter fun k : ℕ ↦ Int.fract (-(k : ℝ) * θ) ∈ U).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hpt : (0 : AddCircle (1 : ℝ)) + k • a = ((-(k : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) := by
      simp [a, neg_mul]
    rw [hpt, hG_coe]
    split_ifs with hkU
    · simpa using (hg_range _).2
    · have hkU' : Int.fract (-(k : ℝ) * θ) ∈ U'ᶜ := fun h ↦ hkU (hU'_sub_U h)
      have h0 : g (Int.fract (-(k : ℝ) * θ)) = 0 := hg0 hkU'
      rw [neg_mul] at h0
      simp [h0]
  have h1 : c' * (K : ℝ) ≤ ∑ k ∈ Finset.range K, G ((0 : AddCircle (1 : ℝ)) + k • a) := by
    have := mul_le_mul_of_nonneg_right havg hK_pos.le
    rwa [inv_mul_eq_div, div_mul_cancel₀ _ hK_pos.ne'] at this
  exact h1.trans hsum_le

end IrrationalRotation

section PowerRatioDensity

/-- Density of even power ratios `{r₂ ^ (2 * n) / r₁ ^ (2 * m) | m, n : ℕ}` in `(0, ∞)` when
`Real.log r₁ / Real.log r₂` is irrational. -/
theorem exists_pow_even_div_mem_Ioo
    {r₁ r₂ : ℝ} (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1) (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1)
    (hirr : Irrational (Real.log r₁ / Real.log r₂))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ m n : ℕ, r₂ ^ (2 * n) / r₁ ^ (2 * m) ∈ Set.Ioo a b := by
  classical
  have hlog₁_neg : Real.log r₁ < 0 := Real.log_neg hr₁0 hr₁1
  have hlog₂_neg : Real.log r₂ < 0 := Real.log_neg hr₂0 hr₂1
  let L₁ : ℝ := -2 * Real.log r₁
  let L₂ : ℝ := -2 * Real.log r₂
  have hL₁_pos : 0 < L₁ := by dsimp [L₁]; linarith
  have hL₂_pos : 0 < L₂ := by dsimp [L₂]; linarith
  let α : ℝ := L₂ / L₁
  have hα_pos : 0 < α := div_pos hL₂_pos hL₁_pos
  have hα_eq : α = (Real.log r₁ / Real.log r₂)⁻¹ := by
    dsimp [α, L₁, L₂]
    rw [inv_div]
    field_simp [hlog₁_neg.ne, hlog₂_neg.ne]
  have hα_irr : Irrational α := hα_eq ▸ hirr.inv
  -- Construct an open subinterval U ⊆ (0, 1) and integer shift z mapping U into (p, q).
  let p : ℝ := Real.log a / L₁
  let q : ℝ := Real.log b / L₁
  have hpq : p < q := div_lt_div_of_pos_right (Real.log_lt_log ha hab) hL₁_pos
  let w : ℝ := min ((q - p) / 4) (1 / 4)
  have hw_pos : 0 < w := lt_min (by linarith) (by norm_num)
  have hw_le_qp : w ≤ (q - p) / 4 := min_le_left _ _
  have hw_le_quarter : w ≤ 1 / 4 := min_le_right _ _
  let x₀ : ℝ := p + 2 * w
  let x₀' : ℝ := if Int.fract x₀ = 0 then x₀ + w / 2 else x₀
  have hfr_pos : 0 < Int.fract x₀' := by
    dsimp [x₀']
    split_ifs with h0
    · rcases Int.fract_eq_zero_iff.mp h0 with ⟨k, hk⟩
      have hfl : ⌊x₀ + w / 2⌋ = k := by
        rw [← hk]
        exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
      rw [Int.fract, hfl, ← hk]
      linarith
    · exact lt_of_le_of_ne (Int.fract_nonneg x₀) (Ne.symm h0)
  have hfr_lt : Int.fract x₀' < 1 := Int.fract_lt_one x₀'
  have hx₀'_lo : p + w ≤ x₀' := by
    dsimp [x₀', x₀]; split_ifs <;> linarith
  have hx₀'_hi : x₀' ≤ q - w := by
    dsimp [x₀', x₀]; split_ifs <;> linarith
  let δ : ℝ := min (w / 2) (min (Int.fract x₀') (1 - Int.fract x₀') / 2)
  have hδ_pos : 0 < δ :=
    lt_min (half_pos hw_pos) (half_pos (lt_min hfr_pos (sub_pos.mpr hfr_lt)))
  have hδ_le_w : δ ≤ w / 2 := min_le_left _ _
  have hδ_le_fr : δ ≤ Int.fract x₀' / 2 :=
    le_trans (min_le_right _ _) (div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le)
  have hδ_le_one_sub : δ ≤ (1 - Int.fract x₀') / 2 :=
    le_trans (min_le_right _ _) (div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le)
  let U : Set ℝ := Set.Ioo (Int.fract x₀' - δ) (Int.fract x₀' + δ)
  have hU_sub : U ⊆ Set.Ioo (0 : ℝ) 1 := by
    intro y hy
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hU_vol : ENNReal.ofReal δ < volume U := by
    rw [Real.volume_Ioo]
    have hsub : (Int.fract x₀' + δ) - (Int.fract x₀' - δ) = 2 * δ := by ring
    rw [hsub]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  let z : ℤ := ⌊x₀'⌋
  have hshift_mem : ∀ y ∈ U, y + (z : ℝ) ∈ Set.Ioo p q := by
    intro y hy
    have hxz : Int.fract x₀' + (z : ℝ) = x₀' := Int.fract_add_floor x₀'
    exact ⟨by linarith [hy.1, hx₀'_lo, hδ_le_w], by linarith [hy.2, hx₀'_hi, hδ_le_w]⟩
  -- Apply irrational-rotation visit frequency lower bound to find a large index n.
  rcases eventually_card_fract_mem_open_ge hα_irr isOpen_Ioo hU_sub (c := δ) (c' := δ / 2)
      (by linarith) hU_vol with ⟨K₀, hK₀⟩
  let N₀ : ℕ := ⌈(|(z : ℝ)| + 2) / α⌉₊ + 1
  let K : ℕ := max K₀ (⌈2 * (N₀ : ℝ) / δ⌉₊ + 1)
  have hK_ge : K₀ ≤ K := le_max_left _ _
  have hcard_ge : (δ / 2) * (K : ℝ) ≤
      (((Finset.range K).filter fun n : ℕ ↦ Int.fract (-(n : ℝ) * α) ∈ U).card : ℝ) := by
    convert hK₀ K hK_ge using 2
    congr 1
    ext n
    simp [U]
  have hK_gt : (N₀ : ℝ) < (δ / 2) * (K : ℝ) := by
    have h1 : 2 * (N₀ : ℝ) / δ < (K : ℝ) := by
      have hceil : 2 * (N₀ : ℝ) / δ ≤ (⌈2 * (N₀ : ℝ) / δ⌉₊ : ℝ) := Nat.le_ceil _
      have hleK : (⌈2 * (N₀ : ℝ) / δ⌉₊ : ℝ) + 1 ≤ (K : ℝ) := by
        dsimp [K]
        exact_mod_cast le_max_right K₀ (⌈2 * (N₀ : ℝ) / δ⌉₊ + 1)
      linarith
    have h2 : 2 * (N₀ : ℝ) < (K : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp h1
    linarith
  have hcard_gt :
      N₀ < ((Finset.range K).filter fun n : ℕ ↦ Int.fract (-(n : ℝ) * α) ∈ U).card := by
    exact_mod_cast lt_of_lt_of_le hK_gt hcard_ge
  have hex_n : ∃ n : ℕ, N₀ ≤ n ∧ Int.fract (-(n : ℝ) * α) ∈ U := by
    by_contra hall
    push Not at hall
    have hsub_range : ((Finset.range K).filter fun n : ℕ ↦ Int.fract (-(n : ℝ) * α) ∈ U) ⊆
        Finset.range N₀ := by
      intro n hn
      rw [Finset.mem_filter] at hn
      rw [Finset.mem_range]
      by_contra hge
      push Not at hge
      exact hall n hge hn.2
    have hle := Finset.card_le_card hsub_range
    rw [Finset.card_range] at hle
    omega
  rcases hex_n with ⟨n, hn_ge, hn_mem⟩
  -- Build m ∈ ℕ from the floor of -n * α and exponentiate back.
  have hnα_gt : |(z : ℝ)| + 2 < (n : ℝ) * α := by
    have hceil : (|(z : ℝ)| + 2) / α ≤ (⌈(|(z : ℝ)| + 2) / α⌉₊ : ℝ) := Nat.le_ceil _
    have hN₀_nat : ⌈(|(z : ℝ)| + 2) / α⌉₊ + 1 ≤ n := hn_ge
    have hN₀_le : (⌈(|(z : ℝ)| + 2) / α⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast hN₀_nat
    have hlt : (|(z : ℝ)| + 2) / α < (n : ℝ) := by linarith
    exact (div_lt_iff₀ hα_pos).mp hlt
  let mInt : ℤ := -⌊-(n : ℝ) * α⌋ + z
  have hmInt_nonneg : 0 ≤ mInt := by
    have hfl_le : (⌊-(n : ℝ) * α⌋ : ℝ) ≤ -(n : ℝ) * α := Int.floor_le _
    have hz_le : -(z : ℝ) ≤ |(z : ℝ)| := neg_le_abs _
    have hreal : (0 : ℝ) < (mInt : ℝ) := by
      dsimp [mInt]
      push_cast
      linarith
    exact_mod_cast hreal.le
  let m : ℕ := mInt.toNat
  have hm_cast : (m : ℝ) = -(⌊-(n : ℝ) * α⌋ : ℝ) + (z : ℝ) := by
    have h1 : (m : ℤ) = mInt := Int.toNat_of_nonneg hmInt_nonneg
    have h2 : (m : ℝ) = (mInt : ℝ) := by exact_mod_cast h1
    simpa [mInt] using h2
  have hcomb : (m : ℝ) - (n : ℝ) * α ∈ Set.Ioo p q := by
    have heq : (m : ℝ) - (n : ℝ) * α = Int.fract (-(n : ℝ) * α) + (z : ℝ) := by
      rw [hm_cast, Int.fract]
      ring
    rw [heq]
    exact hshift_mem _ hn_mem
  have hlog_eq : Real.log (r₂ ^ (2 * n) / r₁ ^ (2 * m)) = ((m : ℝ) - (n : ℝ) * α) * L₁ := by
    rw [Real.log_div (pow_pos hr₂0 _).ne' (pow_pos hr₁0 _).ne', Real.log_pow, Real.log_pow]
    dsimp [α, L₁, L₂]
    field_simp [hlog₁_neg.ne]
    push_cast
    ring
  have hlog_lo : Real.log a < Real.log (r₂ ^ (2 * n) / r₁ ^ (2 * m)) := by
    rw [hlog_eq]
    have := (div_lt_iff₀ hL₁_pos).mp hcomb.1
    linarith
  have hlog_hi : Real.log (r₂ ^ (2 * n) / r₁ ^ (2 * m)) < Real.log b := by
    rw [hlog_eq]
    have := (lt_div_iff₀ hL₁_pos).mp hcomb.2
    linarith
  refine ⟨m, n, ?_, ?_⟩
  · have hpos : 0 < r₂ ^ (2 * n) / r₁ ^ (2 * m) := div_pos (pow_pos hr₂0 _) (pow_pos hr₁0 _)
    rw [← Real.exp_log ha, ← Real.exp_log hpos]
    exact Real.exp_lt_exp.mpr hlog_lo
  · have hpos : 0 < r₂ ^ (2 * n) / r₁ ^ (2 * m) := div_pos (pow_pos hr₂0 _) (pow_pos hr₁0 _)
    have hb : 0 < b := lt_trans ha hab
    rw [← Real.exp_log hpos, ← Real.exp_log hb]
    exact Real.exp_lt_exp.mpr hlog_hi

end PowerRatioDensity

end PaperLib.Dynamics
