module

public import PaperLib.Analysis.HarmonicAnalysis.TrilinearTree.Basic

import PaperLib.Analysis.Calculus.GevreyBump.FourMarginalKernel
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Stopping-Time Sparse Decomposition, Absorption, and Local Sparse Domination

This module implements the (under standard Lean axioms) stopping-time and absorption machinery for
trilinear forms on
$b$-adic interval trees:

1. **Maximal-function bound for finite sparse forms**
   (`mul_quadSparseFormFinset_le_lintegral_maximalLp`).
2. **Step 1 — Scaling from `localTreeConst`**
   (`sum_admissibleTrilinearForm_le_localTreeConst_mul_bounds`,
   `sum_admissibleTrilinearForm_le_localTreeConst_mul_avgs`).
3. **Step 2 — Stopping-time `3/4`-sparse decomposition & global `M_q` bound**:
   stopping threshold `C_stop = 16 ^ (1 / q)`, maximal stopping subintervals `𝒞(J)` satisfying
   `∑_{Q ∈ 𝒞(J)} |Q| ≤ (1 / 4) |J|`, strong induction on `𝒯.card` yielding
   `local_sparse_domination_of_local_bound`, `local_sparse_domination_finset_of_local_bound`, and
   `global_maximal_bound_of_localTreeConst` (`K = (4/3) * 16^(4/q) * B_N(q)`).
4. **Step 4 — Absorption and uniform local sparse domination**:
   from `HasNormalizedLocalTrilinearBound b c₀ C₀ q` (`2 ≤ q`), absorbing `(1/2) B_N(q)` yields
   `uniform_local_trilinear_bound_of_normalized`, `local_sparse_domination_of_normalized`, and
   `local_sparse_domination_finset_of_normalized`.
5. **Non-vacuity and sharpness witnesses**: concrete $b$-adic lattice witness and genuine
   positive and negative witnesses for `IsSparseIntervalFamily`, `IsAdmissibleTrilinearKernel`,
   `IsFiniteRootedSubtree`, `HasScaleSpread`, `HasGlobalMaximalBound`, and
   `HasNormalizedLocalTrilinearBound`.

## Main declarations

* `MeasureTheory.localTreeConst_le_elementary`, `MeasureTheory.localTreeConst_lt_top`,
  `MeasureTheory.mul_quadSparseFormFinset_le_lintegral_maximalLp`.
* `MeasureTheory.sum_admissibleTrilinearForm_le_localTreeConst_mul_bounds`,
  `MeasureTheory.sum_admissibleTrilinearForm_le_localTreeConst_mul_avgs`.
* `MeasureTheory.stoppingThreshold`, `MeasureTheory.local_sparse_domination_of_local_bound`,
  `MeasureTheory.local_sparse_domination_finset_of_local_bound`,
  `MeasureTheory.global_maximal_bound_of_localTreeConst`.
* `MeasureTheory.uniform_local_trilinear_bound_of_normalized`,
  `MeasureTheory.local_sparse_domination_of_normalized`,
  `MeasureTheory.local_sparse_domination_finset_of_normalized`.
* `MeasureTheory.exists_dyadicLattice`, `MeasureTheory.exists_isSparseIntervalFamily`,
  `MeasureTheory.exists_not_isSparseIntervalFamily`,
  `MeasureTheory.exists_isAdmissibleTrilinearKernel`,
  `MeasureTheory.exists_nonzero_isAdmissibleTrilinearKernel`,
  `MeasureTheory.not_isAdmissibleTrilinearKernel_const_one`,
  `MeasureTheory.isFiniteRootedSubtree_three_elem`,
  `MeasureTheory.not_isFiniteRootedSubtree_skip_gen`,
  `MeasureTheory.hasScaleSpread_two_one_pair`, `MeasureTheory.not_hasScaleSpread_two_zero_pair`,
  `MeasureTheory.hasGlobalMaximalBound_margin_one`,
  `MeasureTheory.hasNormalizedLocalTrilinearBound_margin_one`,
  `MeasureTheory.exists_not_hasGlobalMaximalBound_zero_const`,
  `MeasureTheory.exists_not_hasNormalizedLocalTrilinearBound_zero_exp`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Finiteness of `localTreeConst` and Maximal-Function Bound for Sparse Forms -/

section SparseMaximal

/-- Elementary finite upper bound for `B_N(q)`: for `2 ≤ q` and `0 ≤ C₀`,
`localTreeConst b c₀ C₀ q N ≤ (2 C₀)^{2 C₀} (N + 1)`. -/
theorem localTreeConst_le_elementary {b : ℕ} {c₀ C₀ q : ℝ} (hC₀ : 0 ≤ C₀) (hq : 2 ≤ q) (N : ℕ) :
    localTreeConst b c₀ C₀ q N ≤ ENNReal.ofReal ((2 * C₀) ^ (2 * C₀) * ((N : ℝ) + 1)) := by
  classical
  refine localTreeConst_le fun 𝒟 J 𝒯 h𝒯 hN ker hker f₁ f₂ f₃ f₄ hf hnorm ↦ ?_
  have hJ := (h𝒯.2.1 J h𝒯.1).1
  have hvol_sum : ∑ I ∈ 𝒯, volume I ≤ ((N + 1 : ℕ) : ℝ≥0∞) * volume J := by
    have hgen_mem : ∀ I ∈ 𝒯, (𝒟.genOf J - 𝒟.genOf I).toNat ∈ Finset.range (N + 1) := fun I hI ↦ by
      have hI𝒟 := (h𝒯.2.1 I hI).1; have := 𝒟.genOf_le_of_subset hI𝒟 hJ (h𝒯.2.1 I hI).2
      have := (𝒟.volume_le_b_pow_mul_iff hI𝒟 hJ N).mp (hN I hI J h𝒯.1); rw [Finset.mem_range]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hgen_mem]
    calc ∑ d ∈ Finset.range (N + 1), ∑ I ∈ 𝒯 with (𝒟.genOf J - 𝒟.genOf I).toNat = d, volume I
        ≤ ∑ _d ∈ Finset.range (N + 1), volume J := Finset.sum_le_sum fun d _ ↦ by
          have hdisj : (↑(𝒯.filter fun I ↦ (𝒟.genOf J - 𝒟.genOf I).toNat = d) :
              Set (Set ℝ)).Pairwise Disjoint := fun I₁ hI₁ I₂ hI₂ hne ↦ by
            simp only [Finset.mem_coe, Finset.mem_filter] at hI₁ hI₂
            have h1 := (h𝒯.2.1 I₁ hI₁.1).1; have h2 := (h𝒯.2.1 I₂ hI₂.1).1
            have := 𝒟.genOf_le_of_subset h1 hJ (h𝒯.2.1 I₁ hI₁.1).2
            have := 𝒟.genOf_le_of_subset h2 hJ (h𝒯.2.1 I₂ hI₂.1).2
            have heq : 𝒟.genOf I₁ = 𝒟.genOf I₂ := by omega
            rcases 𝒟.intervals_trichotomy h1 h2 with hs | hs | hd
            · exact absurd (𝒟.eq_of_subset_of_genOf_eq h1 h2 hs heq) hne
            · exact absurd (𝒟.eq_of_subset_of_genOf_eq h2 h1 hs heq.symm).symm hne
            · exact hd
          rw [← measure_biUnion_finset hdisj (fun I hI ↦
            𝒟.measurableSet_of_mem_intervals (h𝒯.2.1 I (Finset.mem_filter.mp hI).1).1)]
          exact measure_mono fun x hx ↦ by
            simp only [mem_iUnion, Finset.mem_filter] at hx
            obtain ⟨I, ⟨hI, _⟩, hxI⟩ := hx; exact (h𝒯.2.1 I hI).2 hxI
      _ = ((N + 1 : ℕ) : ℝ≥0∞) * volume J := by simp
  have hterm : ∀ I ∈ 𝒯, ‖admissibleTrilinearForm (ker I) f₁ f₂ f₃ f₄‖ₑ ≤
      ENNReal.ofReal ((2 * C₀) ^ (2 * C₀)) := fun I hI ↦ by
    obtain ⟨a, c, hac, rfl⟩ := 𝒟.exists_Ico_of_mem_intervals (h𝒯.2.1 I hI).1
    obtain ⟨hn1, hn2, hn3, hn4⟩ := hnorm _ hI
    exact (enorm_admissibleTrilinearForm_le hC₀ hq hac (hker _ hI)
      hf.1.restrict hf.2.1.restrict hf.2.2.1.restrict hf.2.2.2.restrict).trans <| by
      simpa using (by gcongr : _ ≤ ENNReal.ofReal ((2 * C₀) ^ (2 * C₀)) * 1 * 1 * 1 * 1)
  calc ∑ I ∈ 𝒯, volume I * ‖admissibleTrilinearForm (ker I) f₁ f₂ f₃ f₄‖ₑ
      ≤ ∑ I ∈ 𝒯, volume I * ENNReal.ofReal ((2 * C₀) ^ (2 * C₀)) :=
        Finset.sum_le_sum fun I hI ↦ mul_le_mul_right (hterm I hI) _
    _ = ENNReal.ofReal ((2 * C₀) ^ (2 * C₀)) * ∑ I ∈ 𝒯, volume I := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ ≤ ENNReal.ofReal ((2 * C₀) ^ (2 * C₀)) * (((N + 1 : ℕ) : ℝ≥0∞) * volume J) :=
        mul_le_mul_right hvol_sum _
    _ = ENNReal.ofReal ((2 * C₀) ^ (2 * C₀) * ((N : ℝ) + 1)) * volume J := by
        rw [← mul_assoc, ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
        congr 2; rw [← Nat.cast_add_one, ENNReal.ofReal_natCast]

/-- Finiteness of `localTreeConst b c₀ C₀ q N` for `2 ≤ q` and `0 ≤ C₀`. -/
theorem localTreeConst_lt_top {b : ℕ} {c₀ C₀ q : ℝ} (hC₀ : 0 ≤ C₀) (hq : 2 ≤ q) (N : ℕ) :
    localTreeConst b c₀ C₀ q N < ⊤ :=
  (localTreeConst_le_elementary hC₀ hq N).trans_lt ENNReal.ofReal_lt_top

/-- Any finite `η`-sparse family of non-degenerate half-open intervals has its four-linear
$L^q$ sparse form dominated by `(1 / η) ∫ ∏ M_q f_j`. -/
theorem mul_quadSparseFormFinset_le_lintegral_maximalLp {η q : ℝ} (hq : 0 < q)
    {S : Finset (Set ℝ)} (hsparse : IsSparseIntervalFamily η (S : Set (Set ℝ)))
    (hIco : ∀ I ∈ S, ∃ a b : ℝ, a < b ∧ I = Ico a b) (f₁ f₂ f₃ f₄ : ℝ → ℝ) :
    ENNReal.ofReal η * quadSparseFormFinset q S f₁ f₂ f₃ f₄ ≤
      ∫⁻ x, maximalLp q f₁ x * maximalLp q f₂ x * maximalLp q f₃ x * maximalLp q f₄ x ∂volume := by
  obtain ⟨E, hE, hdisj⟩ := hsparse
  rw [quadSparseFormFinset_def, Finset.mul_sum]
  calc ∑ I ∈ S, ENNReal.ofReal η * (volume I * intervalLpAvg q f₁ I *
          intervalLpAvg q f₂ I * intervalLpAvg q f₃ I * intervalLpAvg q f₄ I)
      = ∑ I : (S : Set (Set ℝ)), ENNReal.ofReal η * volume I.1 * intervalLpAvg q f₁ I.1 *
          intervalLpAvg q f₂ I.1 * intervalLpAvg q f₃ I.1 * intervalLpAvg q f₄ I.1 := by
        rw [← Finset.sum_coe_sort S]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ I : (S : Set (Set ℝ)), volume (E I) * intervalLpAvg q f₁ I.1 *
          intervalLpAvg q f₂ I.1 * intervalLpAvg q f₃ I.1 * intervalLpAvg q f₄ I.1 :=
        Finset.sum_le_sum fun I _ ↦ by gcongr; exact (hE I).2.2
    _ ≤ ∑ I : (S : Set (Set ℝ)), ∫⁻ x in E I, maximalLp q f₁ x * maximalLp q f₂ x *
          maximalLp q f₃ x * maximalLp q f₄ x ∂volume := Finset.sum_le_sum fun I _ ↦ by
        obtain ⟨a, b, hab, hIeq⟩ := hIco I.1 I.2
        rw [show volume (E I) * intervalLpAvg q f₁ I.1 * intervalLpAvg q f₂ I.1 *
              intervalLpAvg q f₃ I.1 * intervalLpAvg q f₄ I.1 =
            ∫⁻ _x in E I, intervalLpAvg q f₁ I.1 * intervalLpAvg q f₂ I.1 *
              intervalLpAvg q f₃ I.1 * intervalLpAvg q f₄ I.1 ∂volume by
          rw [setLIntegral_const]; ring]
        refine setLIntegral_mono' (hE I).2.1 fun x hx ↦ ?_
        have hxI : x ∈ Ico a b := hIeq ▸ (hE I).1 hx
        have h1 := hIeq.symm ▸ intervalLpAvg_le_maximalLp hq f₁ hab hxI
        have h2 := hIeq.symm ▸ intervalLpAvg_le_maximalLp hq f₂ hab hxI
        have h3 := hIeq.symm ▸ intervalLpAvg_le_maximalLp hq f₃ hab hxI
        have h4 := hIeq.symm ▸ intervalLpAvg_le_maximalLp hq f₄ hab hxI; gcongr
    _ = ∫⁻ x in ⋃ I : (S : Set (Set ℝ)), E I, maximalLp q f₁ x * maximalLp q f₂ x *
          maximalLp q f₃ x * maximalLp q f₄ x ∂volume := by
        rw [lintegral_iUnion (fun I ↦ (hE I).2.1) hdisj, tsum_fintype]
    _ ≤ ∫⁻ x, maximalLp q f₁ x * maximalLp q f₂ x * maximalLp q f₃ x * maximalLp q f₄ x ∂volume :=
        setLIntegral_le_lintegral _ _

end SparseMaximal

/-! ### 2. Step 1 — Scaling from `localTreeConst` -/

section Scaling

/-- Scaling from `localTreeConst`: for any `N`-scale rooted subtree `𝒯` with root `J`, subset
`𝒜 ⊆ 𝒯`, and finite uniform bounds `a₁..a₄` on the $L^q$ averages over `𝒯`,
`∑_{I ∈ 𝒜} |I| |H_I| ≤ B_N(q) |J| a₁ a₂ a₃ a₄`. -/
theorem sum_admissibleTrilinearForm_le_localTreeConst_mul_bounds {b : ℕ} {c₀ C₀ q : ℝ}
    (hC₀ : 0 ≤ C₀) (hq : 0 < q) {N : ℕ} {𝒟 : DyadicLattice b} {J : Set ℝ}
    {𝒯 𝒜 : Finset (Set ℝ)} (h𝒯 : IsFiniteRootedSubtree 𝒟 J 𝒯) (hN : HasScaleSpread b N 𝒯)
    (h𝒜 : 𝒜 ⊆ 𝒯) {ker : Set ℝ → ℝ × ℝ → ℝ}
    (hker : ∀ I ∈ 𝒜, IsAdmissibleTrilinearKernel c₀ C₀ I (ker I))
    {f₁ f₂ f₃ f₄ : ℝ → ℝ}
    (hf : AEMeasurable f₁ volume ∧ AEMeasurable f₂ volume ∧
          AEMeasurable f₃ volume ∧ AEMeasurable f₄ volume)
    {a₁ a₂ a₃ a₄ : ℝ≥0∞}
    (ha₁ : a₁ ≠ ⊤) (ha₂ : a₂ ≠ ⊤) (ha₃ : a₃ ≠ ⊤) (ha₄ : a₄ ≠ ⊤)
    (hbd : ∀ I ∈ 𝒯, intervalLpAvg q f₁ I ≤ a₁ ∧ intervalLpAvg q f₂ I ≤ a₂ ∧
                    intervalLpAvg q f₃ I ≤ a₃ ∧ intervalLpAvg q f₄ I ≤ a₄) :
    ∑ I ∈ 𝒜, volume I * ‖admissibleTrilinearForm (ker I) f₁ f₂ f₃ f₄‖ₑ ≤
      localTreeConst b c₀ C₀ q N * volume J * a₁ * a₂ * a₃ * a₄ := by
  classical
  by_cases h0 : a₁ = 0 ∨ a₂ = 0 ∨ a₃ = 0 ∨ a₄ = 0
  · have hzero : ∀ I ∈ 𝒜, admissibleTrilinearForm (ker I) f₁ f₂ f₃ f₄ = 0 := fun I hI ↦ by
      have hI𝒟 := (h𝒯.2.1 I (h𝒜 hI)).1; have hItop := 𝒟.volume_ne_top_of_mem_intervals hI𝒟
      obtain ⟨b1, b2, b3, b4⟩ := hbd I (h𝒜 hI)
      refine admissibleTrilinearForm_eq_zero_of_ae_zero
        (𝒟.measurableSet_of_mem_intervals hI𝒟) (hker I hI) ?_
      rcases h0 with rfl | rfl | rfl | rfl
      · exact Or.inl <| (intervalLpAvg_eq_zero_iff hq hItop hf.1.restrict).mp (le_zero_iff.mp b1)
      · exact Or.inr <| Or.inl <|
          (intervalLpAvg_eq_zero_iff hq hItop hf.2.1.restrict).mp (le_zero_iff.mp b2)
      · exact Or.inr <| Or.inr <| Or.inl <|
          (intervalLpAvg_eq_zero_iff hq hItop hf.2.2.1.restrict).mp (le_zero_iff.mp b3)
      · exact Or.inr <| Or.inr <| Or.inr <|
          (intervalLpAvg_eq_zero_iff hq hItop hf.2.2.2.restrict).mp (le_zero_iff.mp b4)
    rw [Finset.sum_eq_zero fun I hI ↦ by simp [hzero I hI]]; exact zero_le
  · push Not at h0; obtain ⟨h10, h20, h30, h40⟩ := h0
    have hen : ∀ {a : ℝ≥0∞}, a ≠ 0 → a ≠ ⊤ → ‖a.toReal⁻¹‖ₑ = a⁻¹ := fun {a} h0' ht' ↦ by
      have hr : 0 < a.toReal := ENNReal.toReal_pos h0' ht'
      rw [Real.eNorm_eq_ofReal (inv_nonneg.mpr hr.le), ENNReal.ofReal_inv_of_pos hr,
        ENNReal.ofReal_toReal ht']
    let ker' : Set ℝ → ℝ × ℝ → ℝ := fun I ↦ if I ∈ 𝒜 then ker I else 0
    have hker' : ∀ I ∈ 𝒯, IsAdmissibleTrilinearKernel c₀ C₀ I (ker' I) := fun I _ ↦ by
      dsimp [ker']; split_ifs with hI <;>
        [exact hker I hI; exact isAdmissibleTrilinearKernel_zero hC₀ I]
    let g₁ := a₁.toReal⁻¹ • f₁; let g₂ := a₂.toReal⁻¹ • f₂
    let g₃ := a₃.toReal⁻¹ • f₃; let g₄ := a₄.toReal⁻¹ • f₄
    have hg : AEMeasurable g₁ volume ∧ AEMeasurable g₂ volume ∧
        AEMeasurable g₃ volume ∧ AEMeasurable g₄ volume :=
      ⟨hf.1.const_smul _, hf.2.1.const_smul _, hf.2.2.1.const_smul _, hf.2.2.2.const_smul _⟩
    have hscale1 : ∀ {a : ℝ≥0∞} {f : ℝ → ℝ} {I : Set ℝ}, a ≠ 0 → a ≠ ⊤ →
        intervalLpAvg q f I ≤ a → intervalLpAvg q (a.toReal⁻¹ • f) I ≤ 1 := fun h0' ht' hb ↦ by
      rw [intervalLpAvg_const_smul hq, hen h0' ht']
      exact (mul_le_mul_right hb _).trans_eq (ENNReal.inv_mul_cancel h0' ht')
    have hnorm : ∀ I ∈ 𝒯, intervalLpAvg q g₁ I ≤ 1 ∧ intervalLpAvg q g₂ I ≤ 1 ∧
        intervalLpAvg q g₃ I ≤ 1 ∧ intervalLpAvg q g₄ I ≤ 1 := fun I hI ↦
      ⟨hscale1 h10 ha₁ (hbd I hI).1, hscale1 h20 ha₂ (hbd I hI).2.1,
       hscale1 h30 ha₃ (hbd I hI).2.2.1, hscale1 h40 ha₄ (hbd I hI).2.2.2⟩
    have htree := sum_admissibleTrilinearForm_le_localTreeConst h𝒯 hN hker' hg hnorm
    have hscale_term : ∀ I ∈ 𝒜,
        ‖admissibleTrilinearForm (ker I) f₁ f₂ f₃ f₄‖ₑ =
        a₁ * a₂ * a₃ * a₄ * ‖admissibleTrilinearForm (ker' I) g₁ g₂ g₃ g₄‖ₑ := fun I hI ↦ by
      rw [show ker' I = ker I by simp [ker', hI], admissibleTrilinearForm_const_smul, eNorm_mul]
      have hmul : ‖a₁.toReal⁻¹ * a₂.toReal⁻¹ * a₃.toReal⁻¹ * a₄.toReal⁻¹‖ₑ =
          a₁⁻¹ * a₂⁻¹ * a₃⁻¹ * a₄⁻¹ := by
        simp only [eNorm_mul, hen h10 ha₁, hen h20 ha₂, hen h30 ha₃, hen h40 ha₄]
      rw [hmul, ← mul_assoc, show a₁ * a₂ * a₃ * a₄ * (a₁⁻¹ * a₂⁻¹ * a₃⁻¹ * a₄⁻¹) = 1 by
        calc _ = (a₁ * a₁⁻¹) * (a₂ * a₂⁻¹) * (a₃ * a₃⁻¹) * (a₄ * a₄⁻¹) := by ring
          _ = 1 := by
            rw [ENNReal.mul_inv_cancel h10 ha₁, ENNReal.mul_inv_cancel h20 ha₂,
              ENNReal.mul_inv_cancel h30 ha₃, ENNReal.mul_inv_cancel h40 ha₄]; simp, one_mul]
    calc ∑ I ∈ 𝒜, volume I * ‖admissibleTrilinearForm (ker I) f₁ f₂ f₃ f₄‖ₑ
        = a₁ * a₂ * a₃ * a₄ *
            ∑ I ∈ 𝒜, volume I * ‖admissibleTrilinearForm (ker' I) g₁ g₂ g₃ g₄‖ₑ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun I hI ↦ by rw [hscale_term I hI]; ring
      _ ≤ a₁ * a₂ * a₃ * a₄ *
            ∑ I ∈ 𝒯, volume I * ‖admissibleTrilinearForm (ker' I) g₁ g₂ g₃ g₄‖ₑ :=
          mul_le_mul_right (Finset.sum_le_sum_of_subset h𝒜) _
      _ ≤ a₁ * a₂ * a₃ * a₄ * (localTreeConst b c₀ C₀ q N * volume J) := mul_le_mul_right htree _
      _ = localTreeConst b c₀ C₀ q N * volume J * a₁ * a₂ * a₃ * a₄ := by ring

/-- Scaling from `localTreeConst` specialized to root averages `⟨f_j⟩_{q, J}`. -/
theorem sum_admissibleTrilinearForm_le_localTreeConst_mul_avgs {b : ℕ} {c₀ C₀ q : ℝ}
    (hC₀ : 0 ≤ C₀) (hq : 0 < q) {N : ℕ} {𝒟 : DyadicLattice b} {J : Set ℝ}
    {𝒯 : Finset (Set ℝ)} (h𝒯 : IsFiniteRootedSubtree 𝒟 J 𝒯) (hN : HasScaleSpread b N 𝒯)
    {ker : Set ℝ → ℝ × ℝ → ℝ} (hker : ∀ I ∈ 𝒯, IsAdmissibleTrilinearKernel c₀ C₀ I (ker I))
    {f₁ f₂ f₃ f₄ : ℝ → ℝ}
    (hf : AEMeasurable f₁ volume ∧ AEMeasurable f₂ volume ∧
          AEMeasurable f₃ volume ∧ AEMeasurable f₄ volume)
    (hfin : intervalLpAvg q f₁ J ≠ ⊤ ∧ intervalLpAvg q f₂ J ≠ ⊤ ∧
            intervalLpAvg q f₃ J ≠ ⊤ ∧ intervalLpAvg q f₄ J ≠ ⊤)
    (hbd : ∀ I ∈ 𝒯, intervalLpAvg q f₁ I ≤ intervalLpAvg q f₁ J ∧
      intervalLpAvg q f₂ I ≤ intervalLpAvg q f₂ J ∧ intervalLpAvg q f₃ I ≤ intervalLpAvg q f₃ J ∧
      intervalLpAvg q f₄ I ≤ intervalLpAvg q f₄ J) :
    ∑ I ∈ 𝒯, volume I * ‖admissibleTrilinearForm (ker I) f₁ f₂ f₃ f₄‖ₑ ≤
      localTreeConst b c₀ C₀ q N * volume J * intervalLpAvg q f₁ J * intervalLpAvg q f₂ J *
        intervalLpAvg q f₃ J * intervalLpAvg q f₄ J :=
  sum_admissibleTrilinearForm_le_localTreeConst_mul_bounds hC₀ hq h𝒯 hN Subset.rfl hker hf
    hfin.1 hfin.2.1 hfin.2.2.1 hfin.2.2.2 hbd

end Scaling

/-! ### 3. Step 2 — Stopping-Time `3/4`-Sparse Decomposition and Global Maximal Bound -/

section StoppingTime

/-- Stopping threshold `C_stop = 16 ^ (1 / q)` ensuring `∑_{Q ∈ ch(J)} |Q| ≤ (1 / 4) |J|`. -/
noncomputable def stoppingThreshold (q : ℝ) : ℝ := (16 : ℝ) ^ (1 / q)

theorem stoppingThreshold_def (q : ℝ) : stoppingThreshold q = (16 : ℝ) ^ (1 / q) := rfl

/-- Positivity of the stopping threshold `16 ^ (1 / q)`. -/
theorem stoppingThreshold_pos (q : ℝ) : 0 < stoppingThreshold q :=
  Real.rpow_pos_of_pos (by norm_num) _

private theorem ofReal_stoppingThreshold_rpow_q {q : ℝ} (hq : 0 < q) :
    ENNReal.ofReal (stoppingThreshold q) ^ q = 16 := by
  rw [stoppingThreshold, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by norm_num) _) hq.le,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16), one_div_mul_cancel hq.ne', Real.rpow_one]
  norm_num

private theorem sum_union_le_ennreal {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ≥0∞) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x :=
  le_self_add.trans_eq (Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f))

private theorem sum_biUnion_le_ennreal {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ≥0∞) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_ennreal _ _ f).trans (add_le_add_right ih _)

private theorem chebyshev_stopping_single {q : ℝ} (hq : 0 < q) {J : Set ℝ}
    (hJ₀ : volume J ≠ 0) (hJtop : volume J ≠ ⊤) {𝒞 : Finset (Set ℝ)}
    (hsub : ∀ Q ∈ 𝒞, Q ⊆ J) (hmeas : ∀ Q ∈ 𝒞, MeasurableSet Q)
    (hdisj : (𝒞 : Set (Set ℝ)).Pairwise Disjoint)
    (hQ₀ : ∀ Q ∈ 𝒞, volume Q ≠ 0) (hQtop : ∀ Q ∈ 𝒞, volume Q ≠ ⊤)
    {f : ℝ → ℝ} (hfin : intervalLpAvg q f J ≠ ⊤)
    (hgt : ∀ Q ∈ 𝒞, (16 : ℝ≥0∞) * intervalLpAvg q f J ^ q < intervalLpAvg q f Q ^ q) :
    (16 : ℝ≥0∞) * ∑ Q ∈ 𝒞, volume Q ≤ volume J := by
  by_cases h0 : intervalLpAvg q f J = 0
  · have h𝒞0 : 𝒞 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun Q hQ ↦ by
      have hgtQ := hgt Q hQ; rw [h0, ENNReal.zero_rpow_of_pos hq, mul_zero] at hgtQ
      have hintJ : ∫⁻ x in J, ‖f x‖ₑ ^ q ∂volume = 0 := by
        rw [← volume_mul_intervalLpAvg_rpow hq f hJ₀ hJtop, h0,
          ENNReal.zero_rpow_of_pos hq, mul_zero]
      have hintQ := le_zero_iff.mp ((lintegral_mono_set (hsub Q hQ)).trans_eq hintJ)
      have hQavg : intervalLpAvg q f Q ^ q = 0 := by
        rw [intervalLpAvg_rpow hq, setLAverage_eq, hintQ, ENNReal.zero_div]
      exact (not_lt_of_ge (le_of_eq hQavg)) hgtQ
    rw [h𝒞0]; simp
  · have hpow_ne0 : intervalLpAvg q f J ^ q ≠ 0 := by
      rw [ne_eq, ENNReal.rpow_eq_zero_iff]; push Not; exact ⟨fun h ↦ (h0 h).elim, fun _ ↦ hq.le⟩
    have hpow_top : intervalLpAvg q f J ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq.le hfin
    refine (ENNReal.mul_le_mul_iff_left hpow_ne0 hpow_top).mp ?_
    calc (16 * ∑ Q ∈ 𝒞, volume Q) * intervalLpAvg q f J ^ q
        = ∑ Q ∈ 𝒞, volume Q * (16 * intervalLpAvg q f J ^ q) := by
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ Q ∈ 𝒞, volume Q * intervalLpAvg q f Q ^ q :=
          Finset.sum_le_sum fun Q hQ ↦ mul_le_mul_right (hgt Q hQ).le _
      _ = ∑ Q ∈ 𝒞, ∫⁻ x in Q, ‖f x‖ₑ ^ q ∂volume :=
          Finset.sum_congr rfl fun Q hQ ↦ volume_mul_intervalLpAvg_rpow hq f (hQ₀ Q hQ) (hQtop Q hQ)
      _ = ∫⁻ x in ⋃ Q ∈ 𝒞, Q, ‖f x‖ₑ ^ q ∂volume :=
          (lintegral_biUnion_finset hdisj (fun Q hQ ↦ hmeas Q hQ) _).symm
      _ ≤ ∫⁻ x in J, ‖f x‖ₑ ^ q ∂volume := lintegral_mono_set (iUnion₂_subset fun Q hQ ↦ hsub Q hQ)
      _ = volume J * intervalLpAvg q f J ^ q := (volume_mul_intervalLpAvg_rpow hq f hJ₀ hJtop).symm

private lemma stopping_children_properties {b : ℕ} {q : ℝ} (hq : 0 < q)
    {𝒟 : DyadicLattice b} {J : Set ℝ} {𝒯 : Finset (Set ℝ)}
    (h𝒯 : IsFiniteRootedSubtree 𝒟 J 𝒯) {f₁ f₂ f₃ f₄ : ℝ → ℝ}
    (hfin : intervalLpAvg q f₁ J ≠ ⊤ ∧ intervalLpAvg q f₂ J ≠ ⊤ ∧
            intervalLpAvg q f₃ J ≠ ⊤ ∧ intervalLpAvg q f₄ J ≠ ⊤) :
    ∃ 𝒞 : Finset (Set ℝ), 𝒞 ⊆ 𝒯 ∧ J ∉ 𝒞 ∧ (𝒞 : Set (Set ℝ)).Pairwise Disjoint ∧
      (∀ I ∈ 𝒯,
        ((16 : ℝ≥0∞) * intervalLpAvg q f₁ J ^ q < intervalLpAvg q f₁ I ^ q ∨
         (16 : ℝ≥0∞) * intervalLpAvg q f₂ J ^ q < intervalLpAvg q f₂ I ^ q ∨
         (16 : ℝ≥0∞) * intervalLpAvg q f₃ J ^ q < intervalLpAvg q f₃ I ^ q ∨
         (16 : ℝ≥0∞) * intervalLpAvg q f₄ J ^ q < intervalLpAvg q f₄ I ^ q) →
        ∃ Q ∈ 𝒞, I ⊆ Q) ∧
      MeasurableSet (J \ ⋃ Q ∈ 𝒞, Q) ∧
      ENNReal.ofReal (3 / 4) * volume J ≤ volume (J \ ⋃ Q ∈ 𝒞, Q) := by
  classical
  have hJ𝒟 := (h𝒯.2.1 J h𝒯.1).1
  have hJ₀ := 𝒟.volume_ne_zero_of_mem_intervals hJ𝒟
  have hJtop := 𝒟.volume_ne_top_of_mem_intervals hJ𝒟
  let isBad : Set ℝ → Prop := fun I ↦
    (16 : ℝ≥0∞) * intervalLpAvg q f₁ J ^ q < intervalLpAvg q f₁ I ^ q ∨
    (16 : ℝ≥0∞) * intervalLpAvg q f₂ J ^ q < intervalLpAvg q f₂ I ^ q ∨
    (16 : ℝ≥0∞) * intervalLpAvg q f₃ J ^ q < intervalLpAvg q f₃ I ^ q ∨
    (16 : ℝ≥0∞) * intervalLpAvg q f₄ J ^ q < intervalLpAvg q f₄ I ^ q
  let ℬ : Finset (Set ℝ) := 𝒯.filter isBad
  have hJ_not_bad : J ∉ ℬ := by
    simp only [ℬ, Finset.mem_filter, isBad, not_and]; intro _
    have h16 : ∀ a : ℝ≥0∞, a ≤ (16 : ℝ≥0∞) * a := fun _ ↦
      le_mul_of_one_le_left zero_le (by norm_num)
    push Not; exact ⟨h16 _, h16 _, h16 _, h16 _⟩
  let 𝒞 : Finset (Set ℝ) := ℬ.filter fun Q ↦ ∀ R ∈ ℬ, Q ⊆ R → R = Q
  have h𝒞_sub_ℬ : 𝒞 ⊆ ℬ := Finset.filter_subset _ _
  have h𝒞_sub_𝒯 : 𝒞 ⊆ 𝒯 := h𝒞_sub_ℬ.trans (Finset.filter_subset _ _)
  have h𝒞_disj : (𝒞 : Set (Set ℝ)).Pairwise Disjoint := fun Q₁ hQ₁ Q₂ hQ₂ hne ↦ by
    rcases 𝒟.intervals_trichotomy (h𝒯.2.1 Q₁ (h𝒞_sub_𝒯 hQ₁)).1 (h𝒯.2.1 Q₂ (h𝒞_sub_𝒯 hQ₂)).1
      with hs | hs | hd
    · exact absurd ((Finset.mem_filter.mp hQ₁).2 Q₂ (h𝒞_sub_ℬ hQ₂) hs).symm hne
    · exact absurd ((Finset.mem_filter.mp hQ₂).2 Q₁ (h𝒞_sub_ℬ hQ₁) hs) hne
    · exact hd
  have hℬ_covered : ∀ I ∈ ℬ, ∃ Q ∈ 𝒞, I ⊆ Q := fun I hI ↦ by
    obtain ⟨Q, hQS, hQmax⟩ := (ℬ.filter fun R ↦ I ⊆ R).exists_max_image (fun R ↦ 𝒟.genOf R)
      ⟨I, Finset.mem_filter.mpr ⟨hI, Subset.rfl⟩⟩
    obtain ⟨hQℬ, hIQ⟩ := Finset.mem_filter.mp hQS
    refine ⟨Q, Finset.mem_filter.mpr ⟨hQℬ, fun R hR hQR ↦ ?_⟩, hIQ⟩
    have hgen_le := hQmax R (Finset.mem_filter.mpr ⟨hR, hIQ.trans hQR⟩)
    have hQ𝒟 := (h𝒯.2.1 Q (Finset.filter_subset _ _ hQℬ)).1
    have hR𝒟 := (h𝒯.2.1 R (Finset.filter_subset _ _ hR)).1
    exact (𝒟.eq_of_subset_of_genOf_eq hQ𝒟 hR𝒟 hQR
      (le_antisymm (𝒟.genOf_le_of_subset hQ𝒟 hR𝒟 hQR) hgen_le)).symm
  have h𝒞_vol : (4 : ℝ≥0∞) * ∑ Q ∈ 𝒞, volume Q ≤ volume J := by
    let 𝒞₁ := 𝒞.filter fun Q ↦ (16 : ℝ≥0∞) * intervalLpAvg q f₁ J ^ q < intervalLpAvg q f₁ Q ^ q
    let 𝒞₂ := 𝒞.filter fun Q ↦ (16 : ℝ≥0∞) * intervalLpAvg q f₂ J ^ q < intervalLpAvg q f₂ Q ^ q
    let 𝒞₃ := 𝒞.filter fun Q ↦ (16 : ℝ≥0∞) * intervalLpAvg q f₃ J ^ q < intervalLpAvg q f₃ Q ^ q
    let 𝒞₄ := 𝒞.filter fun Q ↦ (16 : ℝ≥0∞) * intervalLpAvg q f₄ J ^ q < intervalLpAvg q f₄ Q ^ q
    have hbd_j : ∀ (𝒞j : Finset (Set ℝ)) (f : ℝ → ℝ), 𝒞j ⊆ 𝒞 → intervalLpAvg q f J ≠ ⊤ →
        (∀ Q ∈ 𝒞j, (16 : ℝ≥0∞) * intervalLpAvg q f J ^ q < intervalLpAvg q f Q ^ q) →
        (16 : ℝ≥0∞) * ∑ Q ∈ 𝒞j, volume Q ≤ volume J := fun 𝒞j f hsub hfJ hgt ↦
      chebyshev_stopping_single hq hJ₀ hJtop
        (fun Q hQ ↦ (h𝒯.2.1 Q (h𝒞_sub_𝒯 (hsub hQ))).2)
        (fun Q hQ ↦ 𝒟.measurableSet_of_mem_intervals (h𝒯.2.1 Q (h𝒞_sub_𝒯 (hsub hQ))).1)
        (h𝒞_disj.mono (Finset.coe_subset.mpr hsub))
        (fun Q hQ ↦ 𝒟.volume_ne_zero_of_mem_intervals (h𝒯.2.1 Q (h𝒞_sub_𝒯 (hsub hQ))).1)
        (fun Q hQ ↦ 𝒟.volume_ne_top_of_mem_intervals (h𝒯.2.1 Q (h𝒞_sub_𝒯 (hsub hQ))).1) hfJ hgt
    have h1 := hbd_j 𝒞₁ f₁ (Finset.filter_subset _ _) hfin.1 fun _ hQ ↦ (Finset.mem_filter.mp hQ).2
    have h2 := hbd_j 𝒞₂ f₂ (Finset.filter_subset _ _) hfin.2.1
      fun _ hQ ↦ (Finset.mem_filter.mp hQ).2
    have h3 := hbd_j 𝒞₃ f₃ (Finset.filter_subset _ _) hfin.2.2.1
      fun _ hQ ↦ (Finset.mem_filter.mp hQ).2
    have h4 := hbd_j 𝒞₄ f₄ (Finset.filter_subset _ _) hfin.2.2.2
      fun _ hQ ↦ (Finset.mem_filter.mp hQ).2
    have hcov : 𝒞 ⊆ 𝒞₁ ∪ (𝒞₂ ∪ (𝒞₃ ∪ 𝒞₄)) := fun Q hQ ↦ by
      rcases (Finset.mem_filter.mp (h𝒞_sub_ℬ hQ)).2 with g1 | g2 | g3 | g4
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hQ, g1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hQ, g2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hQ, g3⟩)))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hQ, g4⟩)))
    have hsum_le : ∑ Q ∈ 𝒞, volume Q ≤ (∑ Q ∈ 𝒞₁, volume Q) + (∑ Q ∈ 𝒞₂, volume Q) +
        (∑ Q ∈ 𝒞₃, volume Q) + (∑ Q ∈ 𝒞₄, volume Q) :=
      calc ∑ Q ∈ 𝒞, volume Q
          ≤ ∑ Q ∈ 𝒞₁ ∪ (𝒞₂ ∪ (𝒞₃ ∪ 𝒞₄)), volume Q := Finset.sum_le_sum_of_subset hcov
        _ ≤ (∑ Q ∈ 𝒞₁, volume Q) + ∑ Q ∈ 𝒞₂ ∪ (𝒞₃ ∪ 𝒞₄), volume Q := sum_union_le_ennreal _ _ _
        _ ≤ (∑ Q ∈ 𝒞₁, volume Q) + ((∑ Q ∈ 𝒞₂, volume Q) + ∑ Q ∈ 𝒞₃ ∪ 𝒞₄, volume Q) := by
            gcongr; exact sum_union_le_ennreal _ _ _
        _ ≤ (∑ Q ∈ 𝒞₁, volume Q) + ((∑ Q ∈ 𝒞₂, volume Q) +
              ((∑ Q ∈ 𝒞₃, volume Q) + ∑ Q ∈ 𝒞₄, volume Q)) := by
            gcongr; exact sum_union_le_ennreal _ _ _
        _ = _ := by ring
    have h16 : (4 : ℝ≥0∞) * ((4 : ℝ≥0∞) * ∑ Q ∈ 𝒞, volume Q) ≤ (4 : ℝ≥0∞) * volume J := by
      rw [← mul_assoc, show (4 : ℝ≥0∞) * 4 = 16 by norm_num]
      calc (16 : ℝ≥0∞) * ∑ Q ∈ 𝒞, volume Q
          ≤ 16 * ((∑ Q ∈ 𝒞₁, volume Q) + (∑ Q ∈ 𝒞₂, volume Q) +
              (∑ Q ∈ 𝒞₃, volume Q) + (∑ Q ∈ 𝒞₄, volume Q)) := mul_le_mul_right hsum_le _
        _ = 16 * (∑ Q ∈ 𝒞₁, volume Q) + 16 * (∑ Q ∈ 𝒞₂, volume Q) +
              16 * (∑ Q ∈ 𝒞₃, volume Q) + 16 * (∑ Q ∈ 𝒞₄, volume Q) := by ring
        _ ≤ volume J + volume J + volume J + volume J := by gcongr
        _ = 4 * volume J := by ring
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h16
  let U : Set ℝ := ⋃ Q ∈ 𝒞, Q
  have hUm : MeasurableSet U := MeasurableSet.biUnion 𝒞.countable_toSet fun Q hQ ↦
    𝒟.measurableSet_of_mem_intervals (h𝒯.2.1 Q (h𝒞_sub_𝒯 hQ)).1
  have hUsub : U ⊆ J := iUnion₂_subset fun Q hQ ↦ (h𝒯.2.1 Q (h𝒞_sub_𝒯 hQ)).2
  have hUvol : volume U = ∑ Q ∈ 𝒞, volume Q := measure_biUnion_finset h𝒞_disj fun Q hQ ↦
    𝒟.measurableSet_of_mem_intervals (h𝒯.2.1 Q (h𝒞_sub_𝒯 hQ)).1
  have hEJ_vol : ENNReal.ofReal (3 / 4) * volume J ≤ volume (J \ U) := by
    have h4E : 4 * volume (J \ U) + 4 * volume U = 4 * volume J := by
      rw [← mul_add, ← measure_union disjoint_sdiff_left hUm, sdiff_union_of_subset hUsub]
    have h3le : 3 * volume J ≤ 4 * volume (J \ U) :=
      ENNReal.le_of_add_le_add_right
        (ENNReal.mul_ne_top (by norm_num) (ne_top_of_le_ne_top hJtop (measure_mono hUsub))) <|
        (add_le_add_right (hUvol ▸ h𝒞_vol) _).trans_eq (by rw [h4E]; ring)
    rw [show ENNReal.ofReal (3 / 4) = (3 : ℝ≥0∞) / 4 by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
      div_eq_mul_inv, mul_comm (3 : ℝ≥0∞), mul_assoc]
    exact (ENNReal.inv_mul_le_iff (by norm_num) (by norm_num)).mpr h3le
  exact ⟨𝒞, h𝒞_sub_𝒯, fun h ↦ hJ_not_bad (h𝒞_sub_ℬ h), h𝒞_disj,
    fun I hI hbad ↦ hℬ_covered I (Finset.mem_filter.mpr ⟨hI, hbad⟩),
    (𝒟.measurableSet_of_mem_intervals hJ𝒟).diff hUm, hEJ_vol⟩

private lemma stopping_top_subtree_sum {b : ℕ} {c₀ C₀ q : ℝ} (hC₀ : 0 ≤ C₀) (hq : 0 < q) {N : ℕ}
    {𝒟 : DyadicLattice b} {J : Set ℝ} {𝒯 𝒜 𝒞 𝒯J : Finset (Set ℝ)}
    (h𝒯 : IsFiniteRootedSubtree 𝒟 J 𝒯) (hN : HasScaleSpread b N 𝒯) (h𝒞_sub : 𝒞 ⊆ 𝒯)
    (hJ_not_𝒞 : J ∉ 𝒞) (h𝒯J_iff : ∀ I, I ∈ 𝒯J ↔ I ∈ 𝒯 ∧ ∀ Q ∈ 𝒞, ¬ (I ⊆ Q))
    {ker : Set ℝ → ℝ × ℝ → ℝ}
    (hker : ∀ I ∈ 𝒜, IsAdmissibleTrilinearKernel c₀ C₀ I (ker I)) {f₁ f₂ f₃ f₄ : ℝ → ℝ}
    (hf : AEMeasurable f₁ volume ∧ AEMeasurable f₂ volume ∧
          AEMeasurable f₃ volume ∧ AEMeasurable f₄ volume)
    (hfin : intervalLpAvg q f₁ J ≠ ⊤ ∧ intervalLpAvg q f₂ J ≠ ⊤ ∧
            intervalLpAvg q f₃ J ≠ ⊤ ∧ intervalLpAvg q f₄ J ≠ ⊤)
    (hcov : ∀ I ∈ 𝒯,
      ((16 : ℝ≥0∞) * intervalLpAvg q f₁ J ^ q < intervalLpAvg q f₁ I ^ q ∨
       (16 : ℝ≥0∞) * intervalLpAvg q f₂ J ^ q < intervalLpAvg q f₂ I ^ q ∨
       (16 : ℝ≥0∞) * intervalLpAvg q f₃ J ^ q < intervalLpAvg q f₃ I ^ q ∨
       (16 : ℝ≥0∞) * intervalLpAvg q f₄ J ^ q < intervalLpAvg q f₄ I ^ q) →
      ∃ Q ∈ 𝒞, I ⊆ Q) :
    ∑ I ∈ 𝒜 ∩ 𝒯J, volume I * ‖admissibleTrilinearForm (ker I) f₁ f₂ f₃ f₄‖ₑ ≤
      localTreeConst b c₀ C₀ q N * ENNReal.ofReal (stoppingThreshold q) ^ 4 *
        (volume J * intervalLpAvg q f₁ J * intervalLpAvg q f₂ J *
          intervalLpAvg q f₃ J * intervalLpAvg q f₄ J) := by
  have h𝒯J_sub : 𝒯J ⊆ 𝒯 := fun I hI ↦ (h𝒯J_iff I).mp hI |>.1
  have h𝒯J_root : IsFiniteRootedSubtree 𝒟 J 𝒯J :=
    ⟨(h𝒯J_iff J).mpr ⟨h𝒯.1, fun Q hQ hJQ ↦
        hJ_not_𝒞 (Subset.antisymm hJQ (h𝒯.2.1 Q (h𝒞_sub hQ)).2 ▸ hQ)⟩,
      fun I hI ↦ h𝒯.2.1 I (h𝒯J_sub hI), fun I hI K hK hIK hKJ ↦ (h𝒯J_iff K).mpr
        ⟨h𝒯.2.2 I (h𝒯J_sub hI) K hK hIK hKJ,
          fun Q hQ hKQ ↦ ((h𝒯J_iff I).mp hI).2 Q hQ (hIK.trans hKQ)⟩⟩
  have h𝒯J_bd : ∀ I ∈ 𝒯J,
      intervalLpAvg q f₁ I ≤ ENNReal.ofReal (stoppingThreshold q) * intervalLpAvg q f₁ J ∧
      intervalLpAvg q f₂ I ≤ ENNReal.ofReal (stoppingThreshold q) * intervalLpAvg q f₂ J ∧
      intervalLpAvg q f₃ I ≤ ENNReal.ofReal (stoppingThreshold q) * intervalLpAvg q f₃ J ∧
      intervalLpAvg q f₄ I ≤ ENNReal.ofReal (stoppingThreshold q) * intervalLpAvg q f₄ J := by
    intro I hI
    have hnotBad : ¬ ((16 : ℝ≥0∞) * intervalLpAvg q f₁ J ^ q < intervalLpAvg q f₁ I ^ q ∨
        (16 : ℝ≥0∞) * intervalLpAvg q f₂ J ^ q < intervalLpAvg q f₂ I ^ q ∨
        (16 : ℝ≥0∞) * intervalLpAvg q f₃ J ^ q < intervalLpAvg q f₃ I ^ q ∨
        (16 : ℝ≥0∞) * intervalLpAvg q f₄ J ^ q < intervalLpAvg q f₄ I ^ q) := fun hb ↦ by
      obtain ⟨Q, hQ, hIQ⟩ := hcov I (h𝒯J_sub hI) hb
      exact ((h𝒯J_iff I).mp hI).2 Q hQ hIQ
    simp only [not_or, not_lt] at hnotBad
    have hpow : ∀ {x y : ℝ≥0∞}, x ^ q ≤ (16 : ℝ≥0∞) * y ^ q →
        x ≤ ENNReal.ofReal (stoppingThreshold q) * y := fun {x y} hle ↦ by
      rw [← ofReal_stoppingThreshold_rpow_q hq, ← ENNReal.mul_rpow_of_nonneg _ _ hq.le] at hle
      have h' := ENNReal.rpow_le_rpow hle (one_div_pos.mpr hq).le
      rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne',
        ENNReal.rpow_one, ENNReal.rpow_one] at h'
    exact ⟨hpow hnotBad.1, hpow hnotBad.2.1, hpow hnotBad.2.2.1, hpow hnotBad.2.2.2⟩
  exact (sum_admissibleTrilinearForm_le_localTreeConst_mul_bounds hC₀ hq h𝒯J_root
    (hN.mono_subset h𝒯J_sub) Finset.inter_subset_right
    (fun I hI ↦ hker I (Finset.mem_of_mem_inter_left hI)) hf
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.1)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.2.1)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.2.2.1)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.2.2.2) h𝒯J_bd).trans_eq (by ring)

/-- Core stopping-time induction on a finite rooted subtree `𝒯` returning a `3/4`-sparse subfamily
`𝒮 ⊆ 𝒯` together with explicit remainder sets `E` contained in `J`. -/
private theorem stopping_time_tree_ind {b : ℕ} {c₀ C₀ q : ℝ} (hC₀ : 0 ≤ C₀) (hq : 0 < q) {N : ℕ}
    {𝒟 : DyadicLattice b} {ker : Set ℝ → ℝ × ℝ → ℝ} {f₁ f₂ f₃ f₄ : ℝ → ℝ}
    (hf : AEMeasurable f₁ volume ∧ AEMeasurable f₂ volume ∧
          AEMeasurable f₃ volume ∧ AEMeasurable f₄ volume) :
    ∀ (n : ℕ) (J : Set ℝ) (𝒯 𝒜 : Finset (Set ℝ)),
      𝒯.card ≤ n → IsFiniteRootedSubtree 𝒟 J 𝒯 → HasScaleSpread b N 𝒯 → 𝒜 ⊆ 𝒯 →
      (∀ I ∈ 𝒜, IsAdmissibleTrilinearKernel c₀ C₀ I (ker I)) →
      (intervalLpAvg q f₁ J ≠ ⊤ ∧ intervalLpAvg q f₂ J ≠ ⊤ ∧
       intervalLpAvg q f₃ J ≠ ⊤ ∧ intervalLpAvg q f₄ J ≠ ⊤) →
      ∃ (𝒮 : Finset (Set ℝ)) (E : Set ℝ → Set ℝ), 𝒮 ⊆ 𝒯 ∧
        (∀ Q ∈ 𝒮, E Q ⊆ Q ∧ MeasurableSet (E Q) ∧
          ENNReal.ofReal (3 / 4) * volume Q ≤ volume (E Q)) ∧
        (𝒮 : Set (Set ℝ)).Pairwise (Disjoint on E) ∧
        ∑ I ∈ 𝒜, volume I * ‖admissibleTrilinearForm (ker I) f₁ f₂ f₃ f₄‖ₑ ≤
          localTreeConst b c₀ C₀ q N * ENNReal.ofReal (stoppingThreshold q) ^ 4 *
            quadSparseFormFinset q 𝒮 f₁ f₂ f₃ f₄ := by
  classical
  intro n; induction n with
  | zero =>
    intro J 𝒯 _ hcard h𝒯; exact absurd (Finset.card_pos.mpr ⟨J, h𝒯.1⟩) (Nat.not_lt.mpr hcard)
  | succ n ih =>
    intro J 𝒯 𝒜 hcard h𝒯 hN h𝒜 hker hfin
    have hJ𝒟 := (h𝒯.2.1 J h𝒯.1).1
    have hJ₀ := 𝒟.volume_ne_zero_of_mem_intervals hJ𝒟
    have hJtop := 𝒟.volume_ne_top_of_mem_intervals hJ𝒟
    obtain ⟨𝒞, h𝒞_sub_𝒯, hJ_not_𝒞, h𝒞_disj, hcov, hEJ_meas, hEJ_vol⟩ :=
      stopping_children_properties hq h𝒯 hfin
    let EJ : Set ℝ := J \ ⋃ Q ∈ 𝒞, Q
    let 𝒯J : Finset (Set ℝ) := 𝒯.filter fun I ↦ ∀ Q ∈ 𝒞, ¬ (I ⊆ Q)
    have htop_sum := stopping_top_subtree_sum hC₀ hq h𝒯 hN h𝒞_sub_𝒯 hJ_not_𝒞
      (fun _ ↦ Finset.mem_filter) hker hf hfin hcov
    have hchild : ∀ Q : 𝒞, ∃ (𝒮Q : Finset (Set ℝ)) (EQ : Set ℝ → Set ℝ),
        𝒮Q ⊆ 𝒯.filter (fun I ↦ I ⊆ Q.1) ∧
        (∀ R ∈ 𝒮Q, EQ R ⊆ R ∧ MeasurableSet (EQ R) ∧
          ENNReal.ofReal (3 / 4) * volume R ≤ volume (EQ R)) ∧
        (𝒮Q : Set (Set ℝ)).Pairwise (Disjoint on EQ) ∧
        ∑ I ∈ 𝒜.filter (fun I ↦ I ⊆ Q.1),
            volume I * ‖admissibleTrilinearForm (ker I) f₁ f₂ f₃ f₄‖ₑ ≤
          localTreeConst b c₀ C₀ q N * ENNReal.ofReal (stoppingThreshold q) ^ 4 *
            quadSparseFormFinset q 𝒮Q f₁ f₂ f₃ f₄ := by
      intro ⟨Q, hQ⟩
      let 𝒯Q : Finset (Set ℝ) := 𝒯.filter fun I ↦ I ⊆ Q
      have h𝒯Q_sub : 𝒯Q ⊆ 𝒯 := Finset.filter_subset _ _
      have hJ_not_𝒯Q : J ∉ 𝒯Q := fun h ↦ hJ_not_𝒞 <|
        Subset.antisymm (Finset.mem_filter.mp h).2 (h𝒯.2.1 Q (h𝒞_sub_𝒯 hQ)).2 ▸ hQ
      have hcardQ : 𝒯Q.card ≤ n := by
        have := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨h𝒯Q_sub, fun heq ↦ hJ_not_𝒯Q (heq ▸ h𝒯.1)⟩); omega
      have h𝒯Q_root : IsFiniteRootedSubtree 𝒟 Q 𝒯Q :=
        ⟨Finset.mem_filter.mpr ⟨h𝒞_sub_𝒯 hQ, Subset.rfl⟩,
         fun I hI ↦ ⟨(h𝒯.2.1 I (h𝒯Q_sub hI)).1, (Finset.mem_filter.mp hI).2⟩,
         fun I hI K hK hIK hKQ ↦ Finset.mem_filter.mpr
           ⟨h𝒯.2.2 I (h𝒯Q_sub hI) K hK hIK (hKQ.trans (h𝒯.2.1 Q (h𝒞_sub_𝒯 hQ)).2), hKQ⟩⟩
      have hlt : ∀ {f : ℝ → ℝ}, intervalLpAvg q f J ≠ ⊤ → intervalLpAvg q f Q ≠ ⊤ :=
        fun {f} hfJ ↦ by
          have hintJ : ∫⁻ x in J, ‖f x‖ₑ ^ q ∂volume ≠ ⊤ := by
            rw [← volume_mul_intervalLpAvg_rpow hq f hJ₀ hJtop]
            exact ENNReal.mul_ne_top hJtop (ENNReal.rpow_ne_top_of_nonneg hq.le hfJ)
          rw [intervalLpAvg_def, setLAverage_eq]
          exact ENNReal.rpow_ne_top_of_nonneg (one_div_pos.mpr hq).le
            (ENNReal.div_ne_top (ne_top_of_le_ne_top hintJ
              (lintegral_mono_set (h𝒯.2.1 Q (h𝒞_sub_𝒯 hQ)).2))
              (𝒟.volume_ne_zero_of_mem_intervals (h𝒯.2.1 Q (h𝒞_sub_𝒯 hQ)).1))
      exact ih Q 𝒯Q (𝒜.filter fun I ↦ I ⊆ Q) hcardQ h𝒯Q_root (hN.mono_subset h𝒯Q_sub)
        (fun I hI ↦ Finset.mem_filter.mpr
          ⟨h𝒜 (Finset.mem_filter.mp hI).1, (Finset.mem_filter.mp hI).2⟩)
        (fun I hI ↦ hker I (Finset.mem_filter.mp hI).1)
        ⟨hlt hfin.1, hlt hfin.2.1, hlt hfin.2.2.1, hlt hfin.2.2.2⟩
    choose 𝒮c Ec h𝒮c_sub hEc hEc_disj h𝒮c_sum using hchild
    let 𝒮_children : Finset (Set ℝ) := 𝒞.attach.biUnion 𝒮c
    have hJ_not_sc : J ∉ 𝒮_children := by
      simp only [𝒮_children, Finset.mem_biUnion, Finset.mem_attach, true_and, not_exists]
      rintro ⟨Q, hQ⟩ hJQ
      exact hJ_not_𝒞 (Subset.antisymm (Finset.mem_filter.mp (h𝒮c_sub ⟨Q, hQ⟩ hJQ)).2
        (h𝒯.2.1 Q (h𝒞_sub_𝒯 hQ)).2 ▸ hQ)
    have h𝒮c_pw_disj : Pairwise (Disjoint on 𝒮c) := fun Q₁ Q₂ hne ↦ by
      rw [Function.onFun, Finset.disjoint_left]; intro R hR₁ hR₂
      obtain ⟨a, c, hac, hReq⟩ :=
        𝒟.exists_Ico_of_mem_intervals (h𝒯.2.1 R (Finset.filter_subset _ _ (h𝒮c_sub Q₁ hR₁))).1
      exact Set.disjoint_left.mp (h𝒞_disj Q₁.2 Q₂.2 fun h ↦ hne (Subtype.ext h))
        ((Finset.mem_filter.mp (h𝒮c_sub Q₁ hR₁)).2 (hReq ▸ left_mem_Ico.mpr hac))
        ((Finset.mem_filter.mp (h𝒮c_sub Q₂ hR₂)).2 (hReq ▸ left_mem_Ico.mpr hac))
    let 𝒮 : Finset (Set ℝ) := insert J 𝒮_children
    let E : Set ℝ → Set ℝ := fun R ↦
      if R = J then EJ else if h : ∃ Q : 𝒞, R ∈ 𝒮c Q then Ec h.choose R else ∅
    have hE_J : E J = EJ := by simp [E]
    have hE_child : ∀ (Q : 𝒞) (R : Set ℝ), R ∈ 𝒮c Q → E R = Ec Q R := fun Q R hR ↦ by
      have hRJ : R ≠ J := fun h ↦
        hJ_not_sc (Finset.mem_biUnion.mpr ⟨Q, Finset.mem_attach _ Q, h ▸ hR⟩)
      have hex : ∃ Q' : 𝒞, R ∈ 𝒮c Q' := ⟨Q, hR⟩
      have huniq : hex.choose = Q := by
        by_contra hne; exact Finset.disjoint_left.mp (h𝒮c_pw_disj hne) hex.choose_spec hR
      simp only [E, hRJ, ite_false, hex, dite_true, huniq]
    refine ⟨𝒮, E, fun R hR ↦ ?_, fun R hR ↦ ?_, fun R₁ hR₁ R₂ hR₂ hne ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hR with rfl | hRc
      · exact h𝒯.1
      · obtain ⟨Q, _, hRQ⟩ := Finset.mem_biUnion.mp hRc
        exact (Finset.mem_filter.mp (h𝒮c_sub Q hRQ)).1
    · rcases Finset.mem_insert.mp hR with rfl | hRc
      · rw [hE_J]; exact ⟨sdiff_subset, hEJ_meas, hEJ_vol⟩
      · obtain ⟨Q, _, hRQ⟩ := Finset.mem_biUnion.mp hRc; rw [hE_child Q R hRQ]; exact hEc Q R hRQ
    · rw [Function.onFun]
      rcases Finset.mem_insert.mp hR₁ with rfl | hR₁c <;>
        rcases Finset.mem_insert.mp hR₂ with rfl | hR₂c
      · exact absurd rfl hne
      · obtain ⟨Q₂, _, hRQ₂⟩ := Finset.mem_biUnion.mp hR₂c; rw [hE_J, hE_child Q₂ R₂ hRQ₂]
        exact disjoint_sdiff_left.mono_right
          (((hEc Q₂ R₂ hRQ₂).1.trans (Finset.mem_filter.mp (h𝒮c_sub Q₂ hRQ₂)).2).trans
            (subset_biUnion_of_mem (u := fun Q : Set ℝ ↦ Q) Q₂.2))
      · obtain ⟨Q₁, _, hRQ₁⟩ := Finset.mem_biUnion.mp hR₁c; rw [hE_J, hE_child Q₁ R₁ hRQ₁]
        exact (disjoint_sdiff_left.mono_right
          (((hEc Q₁ R₁ hRQ₁).1.trans (Finset.mem_filter.mp (h𝒮c_sub Q₁ hRQ₁)).2).trans
            (subset_biUnion_of_mem (u := fun Q : Set ℝ ↦ Q) Q₁.2))).symm
      · obtain ⟨Q₁, _, hRQ₁⟩ := Finset.mem_biUnion.mp hR₁c
        obtain ⟨Q₂, _, hRQ₂⟩ := Finset.mem_biUnion.mp hR₂c
        rw [hE_child Q₁ R₁ hRQ₁, hE_child Q₂ R₂ hRQ₂]
        by_cases hQeq : Q₁ = Q₂
        · subst hQeq; exact hEc_disj Q₁ hRQ₁ hRQ₂ hne
        · exact (h𝒞_disj Q₁.2 Q₂.2 fun h ↦ hQeq (Subtype.ext h)).mono
            ((hEc Q₁ R₁ hRQ₁).1.trans (Finset.mem_filter.mp (h𝒮c_sub Q₁ hRQ₁)).2)
            ((hEc Q₂ R₂ hRQ₂).1.trans (Finset.mem_filter.mp (h𝒮c_sub Q₂ hRQ₂)).2)
    · have h𝒜_cov : 𝒜 ⊆ (𝒜 ∩ 𝒯J) ∪ 𝒞.attach.biUnion (fun Q ↦ 𝒜.filter fun I ↦ I ⊆ Q.1) := by
        intro I hI; by_cases hI𝒯J : I ∈ 𝒯J
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hI, hI𝒯J⟩)
        · simp only [𝒯J, Finset.mem_filter, not_and, not_forall, not_not] at hI𝒯J
          obtain ⟨Q, hQ, hIQ⟩ := hI𝒯J (h𝒜 hI)
          exact Finset.mem_union_right _ <| Finset.mem_biUnion.mpr
            ⟨⟨Q, hQ⟩, Finset.mem_attach _ _, Finset.mem_filter.mpr ⟨hI, hIQ⟩⟩
      have hqsf_split : quadSparseFormFinset q 𝒮 f₁ f₂ f₃ f₄ =
          volume J * intervalLpAvg q f₁ J * intervalLpAvg q f₂ J *
            intervalLpAvg q f₃ J * intervalLpAvg q f₄ J +
          ∑ Q ∈ 𝒞.attach, quadSparseFormFinset q (𝒮c Q) f₁ f₂ f₃ f₄ := by
        rw [quadSparseFormFinset_def, Finset.sum_insert hJ_not_sc,
          Finset.sum_biUnion (fun Q₁ _ Q₂ _ hne ↦ h𝒮c_pw_disj hne)]; rfl
      calc ∑ I ∈ 𝒜, volume I * ‖admissibleTrilinearForm (ker I) f₁ f₂ f₃ f₄‖ₑ
          ≤ ∑ I ∈ (𝒜 ∩ 𝒯J) ∪ 𝒞.attach.biUnion (fun Q ↦ 𝒜.filter fun I ↦ I ⊆ Q.1),
              volume I * ‖admissibleTrilinearForm (ker I) f₁ f₂ f₃ f₄‖ₑ :=
            Finset.sum_le_sum_of_subset h𝒜_cov
        _ ≤ (∑ I ∈ 𝒜 ∩ 𝒯J, volume I * ‖admissibleTrilinearForm (ker I) f₁ f₂ f₃ f₄‖ₑ) +
              ∑ I ∈ 𝒞.attach.biUnion (fun Q ↦ 𝒜.filter fun I ↦ I ⊆ Q.1),
                volume I * ‖admissibleTrilinearForm (ker I) f₁ f₂ f₃ f₄‖ₑ :=
            sum_union_le_ennreal _ _ _
        _ ≤ (∑ I ∈ 𝒜 ∩ 𝒯J, volume I * ‖admissibleTrilinearForm (ker I) f₁ f₂ f₃ f₄‖ₑ) +
              ∑ Q ∈ 𝒞.attach, ∑ I ∈ 𝒜.filter (fun I ↦ I ⊆ Q.1),
                volume I * ‖admissibleTrilinearForm (ker I) f₁ f₂ f₃ f₄‖ₑ := by
            gcongr; exact sum_biUnion_le_ennreal _ _ _
        _ ≤ localTreeConst b c₀ C₀ q N * ENNReal.ofReal (stoppingThreshold q) ^ 4 *
              (volume J * intervalLpAvg q f₁ J * intervalLpAvg q f₂ J *
                intervalLpAvg q f₃ J * intervalLpAvg q f₄ J) +
              ∑ Q ∈ 𝒞.attach, localTreeConst b c₀ C₀ q N *
                ENNReal.ofReal (stoppingThreshold q) ^ 4 *
                quadSparseFormFinset q (𝒮c Q) f₁ f₂ f₃ f₄ :=
            add_le_add htop_sum (Finset.sum_le_sum fun Q _ ↦ h𝒮c_sum Q)
        _ = localTreeConst b c₀ C₀ q N * ENNReal.ofReal (stoppingThreshold q) ^ 4 *
              quadSparseFormFinset q 𝒮 f₁ f₂ f₃ f₄ := by rw [hqsf_split, mul_add, Finset.mul_sum]

/-- Rooted-subtree local sparse domination: for any `N`-scale rooted subtree `𝒯` with
root `J` and subset `𝒜 ⊆ 𝒯`, there exists a `3/4`-sparse subfamily `𝒮 ⊆ 𝒯` dominating the sum
by `localTreeConst b c₀ C₀ q N * C_stop^4 * Λ_{q, 𝒮}`. -/
theorem local_sparse_domination_of_local_bound {b : ℕ} {c₀ C₀ q : ℝ} (hC₀ : 0 ≤ C₀) (hq : 0 < q)
    {N : ℕ} {𝒟 : DyadicLattice b} {J : Set ℝ} {𝒯 𝒜 : Finset (Set ℝ)}
    (h𝒯 : IsFiniteRootedSubtree 𝒟 J 𝒯) (hN : HasScaleSpread b N 𝒯) (h𝒜 : 𝒜 ⊆ 𝒯)
    {ker : Set ℝ → ℝ × ℝ → ℝ} (hker : ∀ I ∈ 𝒜, IsAdmissibleTrilinearKernel c₀ C₀ I (ker I))
    {f₁ f₂ f₃ f₄ : ℝ → ℝ}
    (hf : AEMeasurable f₁ volume ∧ AEMeasurable f₂ volume ∧
          AEMeasurable f₃ volume ∧ AEMeasurable f₄ volume)
    (hfin : intervalLpAvg q f₁ J ≠ ⊤ ∧ intervalLpAvg q f₂ J ≠ ⊤ ∧
            intervalLpAvg q f₃ J ≠ ⊤ ∧ intervalLpAvg q f₄ J ≠ ⊤) :
    ∃ 𝒮 : Finset (Set ℝ), 𝒮 ⊆ 𝒯 ∧ IsSparseIntervalFamily (3 / 4) (𝒮 : Set (Set ℝ)) ∧
      ∑ I ∈ 𝒜, volume I * ‖admissibleTrilinearForm (ker I) f₁ f₂ f₃ f₄‖ₑ ≤
        localTreeConst b c₀ C₀ q N * ENNReal.ofReal (stoppingThreshold q) ^ 4 *
          quadSparseFormFinset q 𝒮 f₁ f₂ f₃ f₄ := by
  obtain ⟨𝒮, E, hsub, hE, hdisj, hbd⟩ :=
    stopping_time_tree_ind hC₀ hq hf 𝒯.card J 𝒯 𝒜 le_rfl h𝒯 hN h𝒜 hker hfin
  exact ⟨𝒮, hsub, ⟨fun I ↦ E I.1, fun I ↦ hE I.1 I.2,
    fun I J hne ↦ hdisj I.2 J.2 (fun h ↦ hne (Subtype.ext h))⟩, hbd⟩

private noncomputable def descendantsDownTo {b : ℕ} (𝒟 : DyadicLattice b) (J : Set ℝ) (m : ℤ) :
    Finset (Set ℝ) := by
  classical
  exact (Finset.Icc m (𝒟.genOf J)).biUnion fun n ↦
    ((Finset.Icc ⌊𝒟.left (𝒟.genOf J) (𝒟.idxOf J) / 𝒟.len n - 𝒟.offset n - 1⌋
        ⌈𝒟.right (𝒟.genOf J) (𝒟.idxOf J) / 𝒟.len n - 𝒟.offset n + 1⌉).image
      (𝒟.interval n)).filter fun I ↦ I ⊆ J

private theorem mem_descendantsDownTo_iff {b : ℕ} {𝒟 : DyadicLattice b} {J : Set ℝ}
    (hJ : J ∈ 𝒟.intervals) {m : ℤ} {I : Set ℝ} :
    I ∈ descendantsDownTo 𝒟 J m ↔ I ∈ 𝒟.intervals ∧ I ⊆ J ∧ m ≤ 𝒟.genOf I := by
  classical
  simp only [descendantsDownTo, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter,
    Finset.mem_image]
  constructor
  · rintro ⟨n, ⟨hmn, _⟩, ⟨k, _, rfl⟩, hsub⟩
    exact ⟨𝒟.interval_mem_intervals n k, hsub, by rwa [𝒟.genOf_interval]⟩
  · rintro ⟨hI, hsub, hm⟩
    have hL := 𝒟.len_pos (𝒟.genOf I)
    have hmem : 𝒟.left (𝒟.genOf I) (𝒟.idxOf I) ∈ J := hsub <| by
      have h0 : 𝒟.left (𝒟.genOf I) (𝒟.idxOf I) ∈ 𝒟.interval (𝒟.genOf I) (𝒟.idxOf I) :=
        left_mem_Ico.mpr (𝒟.left_lt_right _ _)
      rwa [𝒟.interval_genOf_idxOf hI] at h0
    rw [← 𝒟.interval_genOf_idxOf hJ, DyadicLattice.interval_def, mem_Ico] at hmem
    refine ⟨𝒟.genOf I, ⟨hm, 𝒟.genOf_le_of_subset hI hJ hsub⟩,
      ⟨𝒟.idxOf I, ⟨?_, ?_⟩, 𝒟.interval_genOf_idxOf hI⟩, hsub⟩
    · have := (div_le_iff₀' hL).mpr hmem.1; exact Int.floor_le_iff.mpr (by linarith)
    · have := (lt_div_iff₀' hL).mpr hmem.2; exact Int.le_ceil_iff.mpr (by linarith)

/-- Local `3/4`-sparse domination for arbitrary finite dyadic collections `ℱ ⊆ 𝒟` of scale spread
at most `N`. -/
theorem local_sparse_domination_finset_of_local_bound {b : ℕ} {c₀ C₀ q : ℝ} (hC₀ : 0 ≤ C₀)
    (hq : 0 < q) {N : ℕ} {𝒟 : DyadicLattice b} {ℱ : Finset (Set ℝ)}
    (hℱ : ∀ I ∈ ℱ, I ∈ 𝒟.intervals) (hN : HasScaleSpread b N ℱ)
    {ker : Set ℝ → ℝ × ℝ → ℝ} (hker : ∀ I ∈ ℱ, IsAdmissibleTrilinearKernel c₀ C₀ I (ker I))
    {f₁ f₂ f₃ f₄ : ℝ → ℝ}
    (hf : AEMeasurable f₁ volume ∧ AEMeasurable f₂ volume ∧
          AEMeasurable f₃ volume ∧ AEMeasurable f₄ volume)
    (hloc : ∀ Q ∈ 𝒟.intervals, intervalLpAvg q f₁ Q ≠ ⊤ ∧ intervalLpAvg q f₂ Q ≠ ⊤ ∧
            intervalLpAvg q f₃ Q ≠ ⊤ ∧ intervalLpAvg q f₄ Q ≠ ⊤) :
    ∃ 𝒮 : Finset (Set ℝ), (∀ Q ∈ 𝒮, Q ∈ 𝒟.intervals) ∧
      IsSparseIntervalFamily (3 / 4) (𝒮 : Set (Set ℝ)) ∧
      ∑ I ∈ ℱ, volume I * ‖admissibleTrilinearForm (ker I) f₁ f₂ f₃ f₄‖ₑ ≤
        localTreeConst b c₀ C₀ q N * ENNReal.ofReal (stoppingThreshold q) ^ 4 *
          quadSparseFormFinset q 𝒮 f₁ f₂ f₃ f₄ := by
  classical
  by_cases hne : ℱ.Nonempty
  · let m : ℤ := ℱ.inf' hne 𝒟.genOf; let M : ℤ := ℱ.sup' hne 𝒟.genOf
    have hmleM : m ≤ M := by
      obtain ⟨I, hI⟩ := hne; exact (Finset.inf'_le 𝒟.genOf hI).trans (Finset.le_sup' 𝒟.genOf hI)
    have hmM : M ≤ m + N := by
      obtain ⟨Imin, hImin, hmin⟩ := ℱ.exists_mem_eq_inf' hne 𝒟.genOf
      obtain ⟨Imax, hImax, hmax⟩ := ℱ.exists_mem_eq_sup' hne 𝒟.genOf
      have := (𝒟.volume_le_b_pow_mul_iff (hℱ Imin hImin) (hℱ Imax hImax) N).mp
        (hN Imin hImin Imax hImax); omega
    let anc : Set ℝ → Set ℝ := fun I ↦ if h : I ∈ 𝒟.intervals ∧ 𝒟.genOf I ≤ M then
      𝒟.interval M (𝒟.exists_unique_ancestor h.2 (𝒟.idxOf I)).choose else I
    have hanc_mem : ∀ I ∈ ℱ, anc I ∈ 𝒟.intervals ∧ 𝒟.genOf (anc I) = M ∧ I ⊆ anc I := fun I hI ↦ by
      have hcond : I ∈ 𝒟.intervals ∧ 𝒟.genOf I ≤ M := ⟨hℱ I hI, Finset.le_sup' 𝒟.genOf hI⟩
      rw [show anc I = 𝒟.interval M (𝒟.exists_unique_ancestor hcond.2 (𝒟.idxOf I)).choose by
        simp [anc, hcond]]
      exact ⟨𝒟.interval_mem_intervals M _, 𝒟.genOf_interval M _,
        (𝒟.interval_genOf_idxOf hcond.1).symm.subset.trans
          (𝒟.exists_unique_ancestor hcond.2 (𝒟.idxOf I)).choose_spec.1⟩
    let 𝒬 : Finset (Set ℝ) := ℱ.image anc
    have h𝒬𝒟 : ∀ Q ∈ 𝒬, Q ∈ 𝒟.intervals ∧ 𝒟.genOf Q = M := fun Q hQ ↦ by
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hQ; exact ⟨(hanc_mem I hI).1, (hanc_mem I hI).2.1⟩
    have h𝒬_disj : (𝒬 : Set (Set ℝ)).Pairwise Disjoint := fun Q₁ hQ₁ Q₂ hQ₂ hne' ↦ by
      obtain ⟨h1, hg1⟩ := h𝒬𝒟 Q₁ hQ₁; obtain ⟨h2, hg2⟩ := h𝒬𝒟 Q₂ hQ₂
      rcases 𝒟.intervals_trichotomy h1 h2 with hs | hs | hd
      · exact absurd (𝒟.eq_of_subset_of_genOf_eq h1 h2 hs (hg1.trans hg2.symm)) hne'
      · exact absurd (𝒟.eq_of_subset_of_genOf_eq h2 h1 hs (hg2.trans hg1.symm)).symm hne'
      · exact hd
    have hperQ : ∀ Q : 𝒬, ∃ (𝒮Q : Finset (Set ℝ)) (EQ : Set ℝ → Set ℝ),
        𝒮Q ⊆ descendantsDownTo 𝒟 Q.1 m ∧
        (∀ R ∈ 𝒮Q, EQ R ⊆ R ∧ MeasurableSet (EQ R) ∧
          ENNReal.ofReal (3 / 4) * volume R ≤ volume (EQ R)) ∧
        (𝒮Q : Set (Set ℝ)).Pairwise (Disjoint on EQ) ∧
        ∑ I ∈ ℱ.filter (fun I ↦ I ⊆ Q.1),
            volume I * ‖admissibleTrilinearForm (ker I) f₁ f₂ f₃ f₄‖ₑ ≤
          localTreeConst b c₀ C₀ q N * ENNReal.ofReal (stoppingThreshold q) ^ 4 *
            quadSparseFormFinset q 𝒮Q f₁ f₂ f₃ f₄ := by
      intro ⟨Q, hQ⟩
      have hQ𝒟 := (h𝒬𝒟 Q hQ).1; have hQg := (h𝒬𝒟 Q hQ).2
      let 𝒯Q := descendantsDownTo 𝒟 Q m
      have h𝒯Q_root : IsFiniteRootedSubtree 𝒟 Q 𝒯Q :=
        ⟨(mem_descendantsDownTo_iff hQ𝒟).mpr ⟨hQ𝒟, Subset.rfl, by omega⟩,
         fun I hI ↦ ⟨((mem_descendantsDownTo_iff hQ𝒟).mp hI).1,
           ((mem_descendantsDownTo_iff hQ𝒟).mp hI).2.1⟩,
         fun I hI K hK hIK hKQ ↦ (mem_descendantsDownTo_iff hQ𝒟).mpr ⟨hK, hKQ,
           ((mem_descendantsDownTo_iff hQ𝒟).mp hI).2.2.trans
             (𝒟.genOf_le_of_subset ((mem_descendantsDownTo_iff hQ𝒟).mp hI).1 hK hIK)⟩⟩
      have h𝒯Q_N : HasScaleSpread b N 𝒯Q := fun I hI J hJ ↦ by
        obtain ⟨hI𝒟, _, hIm⟩ := (mem_descendantsDownTo_iff hQ𝒟).mp hI
        obtain ⟨hJ𝒟, hJQ, _⟩ := (mem_descendantsDownTo_iff hQ𝒟).mp hJ
        rw [𝒟.volume_le_b_pow_mul_iff hI𝒟 hJ𝒟 N]; have := 𝒟.genOf_le_of_subset hJ𝒟 hQ𝒟 hJQ; omega
      have h𝒜Q : ℱ.filter (fun I ↦ I ⊆ Q) ⊆ 𝒯Q := fun I hI ↦
        (mem_descendantsDownTo_iff hQ𝒟).mpr ⟨hℱ I (Finset.mem_filter.mp hI).1,
          (Finset.mem_filter.mp hI).2, Finset.inf'_le 𝒟.genOf (Finset.mem_filter.mp hI).1⟩
      exact stopping_time_tree_ind hC₀ hq hf 𝒯Q.card Q 𝒯Q (ℱ.filter fun I ↦ I ⊆ Q) le_rfl
        h𝒯Q_root h𝒯Q_N h𝒜Q (fun I hI ↦ hker I (Finset.mem_filter.mp hI).1) (hloc Q hQ𝒟)
    choose 𝒮c Ec h𝒮c_sub hEc hEc_disj h𝒮c_sum using hperQ
    have h𝒮c_pw : Pairwise (Disjoint on 𝒮c) := fun Q₁ Q₂ hne' ↦ by
      rw [Function.onFun, Finset.disjoint_left]; intro R hR₁ hR₂
      obtain ⟨hR𝒟, hR₁sub, _⟩ := (mem_descendantsDownTo_iff (h𝒬𝒟 Q₁.1 Q₁.2).1).mp (h𝒮c_sub Q₁ hR₁)
      obtain ⟨_, hR₂sub, _⟩ := (mem_descendantsDownTo_iff (h𝒬𝒟 Q₂.1 Q₂.2).1).mp (h𝒮c_sub Q₂ hR₂)
      obtain ⟨a, c, hac, hReq⟩ := 𝒟.exists_Ico_of_mem_intervals hR𝒟
      have hxR : a ∈ R := hReq ▸ left_mem_Ico.mpr hac
      exact Set.disjoint_left.mp (h𝒬_disj Q₁.2 Q₂.2 fun h ↦ hne' (Subtype.ext h))
        (hR₁sub hxR) (hR₂sub hxR)
    let 𝒮 : Finset (Set ℝ) := 𝒬.attach.biUnion 𝒮c
    let E : Set ℝ → Set ℝ := fun R ↦ if h : ∃ Q : 𝒬, R ∈ 𝒮c Q then Ec h.choose R else ∅
    have hE_eq : ∀ (Q : 𝒬) (R : Set ℝ), R ∈ 𝒮c Q → E R = Ec Q R := fun Q R hR ↦ by
      have hex : ∃ Q' : 𝒬, R ∈ 𝒮c Q' := ⟨Q, hR⟩
      have huniq : hex.choose = Q := by
        by_contra hne'; exact Finset.disjoint_left.mp (h𝒮c_pw hne') hex.choose_spec hR
      simp only [E, hex, dite_true, huniq]
    refine ⟨𝒮, fun R hR ↦ ?_, ⟨fun R ↦ E R.1, fun R ↦ ?_, fun R₁ R₂ hne' ↦ ?_⟩, ?_⟩
    · obtain ⟨Q, _, hRQ⟩ := Finset.mem_biUnion.mp hR
      exact ((mem_descendantsDownTo_iff (h𝒬𝒟 Q.1 Q.2).1).mp (h𝒮c_sub Q hRQ)).1
    · dsimp only; obtain ⟨Q, _, hRQ⟩ := Finset.mem_biUnion.mp R.2
      rw [hE_eq Q R.1 hRQ]; exact hEc Q R.1 hRQ
    · obtain ⟨Q₁, _, hR₁Q⟩ := Finset.mem_biUnion.mp R₁.2
      obtain ⟨Q₂, _, hR₂Q⟩ := Finset.mem_biUnion.mp R₂.2
      rw [Function.onFun, hE_eq Q₁ R₁.1 hR₁Q, hE_eq Q₂ R₂.1 hR₂Q]
      by_cases hQeq : Q₁ = Q₂
      · subst hQeq; exact hEc_disj Q₁ hR₁Q hR₂Q (fun h ↦ hne' (Subtype.ext h))
      · exact (h𝒬_disj Q₁.2 Q₂.2 fun h ↦ hQeq (Subtype.ext h)).mono
          ((hEc Q₁ R₁.1 hR₁Q).1.trans
            ((mem_descendantsDownTo_iff (h𝒬𝒟 Q₁.1 Q₁.2).1).mp (h𝒮c_sub Q₁ hR₁Q)).2.1)
          ((hEc Q₂ R₂.1 hR₂Q).1.trans
            ((mem_descendantsDownTo_iff (h𝒬𝒟 Q₂.1 Q₂.2).1).mp (h𝒮c_sub Q₂ hR₂Q)).2.1)
    · have hℱ_cov : ℱ ⊆ 𝒬.attach.biUnion fun Q ↦ ℱ.filter fun I ↦ I ⊆ Q.1 := fun I hI ↦
        Finset.mem_biUnion.mpr ⟨⟨anc I, Finset.mem_image_of_mem anc hI⟩, Finset.mem_attach _ _,
          Finset.mem_filter.mpr ⟨hI, (hanc_mem I hI).2.2⟩⟩
      have hqsf : quadSparseFormFinset q 𝒮 f₁ f₂ f₃ f₄ =
          ∑ Q ∈ 𝒬.attach, quadSparseFormFinset q (𝒮c Q) f₁ f₂ f₃ f₄ := by
        rw [quadSparseFormFinset_def, Finset.sum_biUnion (fun Q₁ _ Q₂ _ hne' ↦ h𝒮c_pw hne')]; rfl
      calc ∑ I ∈ ℱ, volume I * ‖admissibleTrilinearForm (ker I) f₁ f₂ f₃ f₄‖ₑ
          ≤ ∑ I ∈ 𝒬.attach.biUnion (fun Q ↦ ℱ.filter fun I ↦ I ⊆ Q.1),
              volume I * ‖admissibleTrilinearForm (ker I) f₁ f₂ f₃ f₄‖ₑ :=
            Finset.sum_le_sum_of_subset hℱ_cov
        _ ≤ ∑ Q ∈ 𝒬.attach, ∑ I ∈ ℱ.filter (fun I ↦ I ⊆ Q.1),
              volume I * ‖admissibleTrilinearForm (ker I) f₁ f₂ f₃ f₄‖ₑ :=
            sum_biUnion_le_ennreal _ _ _
        _ ≤ ∑ Q ∈ 𝒬.attach, localTreeConst b c₀ C₀ q N * ENNReal.ofReal (stoppingThreshold q) ^ 4 *
              quadSparseFormFinset q (𝒮c Q) f₁ f₂ f₃ f₄ := Finset.sum_le_sum fun Q _ ↦ h𝒮c_sum Q
        _ = localTreeConst b c₀ C₀ q N * ENNReal.ofReal (stoppingThreshold q) ^ 4 *
              quadSparseFormFinset q 𝒮 f₁ f₂ f₃ f₄ := by rw [hqsf, Finset.mul_sum]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne; exact ⟨∅, by simp, by simp, by simp⟩

/-- Global maximal-function bound from `localTreeConst`: for `2 ≤ q` and `0 ≤ C₀`,
`HasGlobalMaximalBound b c₀ C₀ q N K` holds with
`K = (4 / 3) * (stoppingThreshold q) ^ 4 * (localTreeConst b c₀ C₀ q N).toReal`. -/
theorem global_maximal_bound_of_localTreeConst {b : ℕ} {c₀ C₀ q : ℝ} (hC₀ : 0 ≤ C₀) (hq : 2 ≤ q)
    (N : ℕ) : HasGlobalMaximalBound b c₀ C₀ q N
      ((4 / 3 : ℝ) * (stoppingThreshold q) ^ 4 * (localTreeConst b c₀ C₀ q N).toReal) := by
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) hq
  have hBtop : localTreeConst b c₀ C₀ q N ≠ ⊤ := (localTreeConst_lt_top hC₀ hq N).ne
  intro 𝒟 ℱ hℱ hN ker hker g₁ g₂ g₃ g₄ hg _ hLq
  have hloc : ∀ Q ∈ 𝒟.intervals, intervalLpAvg q g₁ Q ≠ ⊤ ∧ intervalLpAvg q g₂ Q ≠ ⊤ ∧
      intervalLpAvg q g₃ Q ≠ ⊤ ∧ intervalLpAvg q g₄ Q ≠ ⊤ := fun Q hQ ↦ by
    have hfin : ∀ {g : ℝ → ℝ}, ∫⁻ x, ‖g x‖ₑ ^ q ∂volume < ⊤ → intervalLpAvg q g Q ≠ ⊤ :=
      fun {g} hlt ↦ by
        rw [intervalLpAvg_def, setLAverage_eq]
        exact ENNReal.rpow_ne_top_of_nonneg (one_div_pos.mpr hq0).le
          (ENNReal.div_ne_top (ne_top_of_le_ne_top hlt.ne (setLIntegral_le_lintegral _ _))
            (𝒟.volume_ne_zero_of_mem_intervals hQ))
    exact ⟨hfin hLq.1, hfin hLq.2.1, hfin hLq.2.2.1, hfin hLq.2.2.2⟩
  obtain ⟨𝒮, h𝒮𝒟, hsparse, hdom⟩ :=
    local_sparse_domination_finset_of_local_bound hC₀ hq0 hℱ hN hker hg hloc
  have hmax := mul_quadSparseFormFinset_le_lintegral_maximalLp hq0 hsparse
    (fun I hI ↦ 𝒟.exists_Ico_of_mem_intervals (h𝒮𝒟 I hI)) g₁ g₂ g₃ g₄
  have hqsf_le : quadSparseFormFinset q 𝒮 g₁ g₂ g₃ g₄ ≤ ENNReal.ofReal (4 / 3) *
      ∫⁻ x, maximalLp q g₁ x * maximalLp q g₂ x * maximalLp q g₃ x * maximalLp q g₄ x ∂volume := by
    have hinv : ENNReal.ofReal (4 / 3) * ENNReal.ofReal (3 / 4) = 1 := by
      rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
    calc quadSparseFormFinset q 𝒮 g₁ g₂ g₃ g₄
        = ENNReal.ofReal (4 / 3) * (ENNReal.ofReal (3 / 4) *
            quadSparseFormFinset q 𝒮 g₁ g₂ g₃ g₄) := by rw [← mul_assoc, hinv, one_mul]
      _ ≤ ENNReal.ofReal (4 / 3) * ∫⁻ x, maximalLp q g₁ x * maximalLp q g₂ x *
            maximalLp q g₃ x * maximalLp q g₄ x ∂volume := mul_le_mul_right hmax _
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_pow (stoppingThreshold_pos q).le, ENNReal.ofReal_toReal hBtop,
    show ENNReal.ofReal (4 / 3) * ENNReal.ofReal (stoppingThreshold q) ^ 4 *
        localTreeConst b c₀ C₀ q N =
      localTreeConst b c₀ C₀ q N * ENNReal.ofReal (stoppingThreshold q) ^ 4 *
        ENNReal.ofReal (4 / 3) by ring, mul_assoc]
  exact hdom.trans (mul_le_mul_right hqsf_le _)

end StoppingTime

/-! ### 4. Absorption and Uniform Local Sparse Domination -/

section Absorption

/-- Uniform local tree bound by absorption: from `HasNormalizedLocalTrilinearBound`, absorbing
`(1 / 2) B_N(q)` yields a constant `B > 0` independent of `N` with
`localTreeConst b c₀ C₀ q N ≤ ENNReal.ofReal B`. -/
theorem uniform_local_trilinear_bound_of_normalized {b : ℕ} {c₀ C₀ q : ℝ} (hC₀ : 0 ≤ C₀)
    (hq : 2 ≤ q) (hnorm : HasNormalizedLocalTrilinearBound b c₀ C₀ q) :
    ∃ B > 0, ∀ N : ℕ, localTreeConst b c₀ C₀ q N ≤ ENNReal.ofReal B := by
  obtain ⟨ε₀, hε₀, hε_bound⟩ := hnorm
  let M : ℝ := (4 / 3 : ℝ) * (stoppingThreshold q) ^ 4
  have hMpos : 0 < M := mul_pos (by norm_num) (pow_pos (stoppingThreshold_pos q) 4)
  let ε : ℝ := min ε₀ ((2 * M)⁻¹); have hε_pos : 0 < ε := lt_min hε₀ (inv_pos.mpr (by positivity))
  have hεM : ε * M ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hMpos.le).trans_eq (by field_simp [hMpos.ne'])
  obtain ⟨C, hCpos, hC⟩ := hε_bound ε hε_pos (min_le_left _ _)
  refine ⟨2 * C, by linarith, fun N ↦ ?_⟩
  have hBtop : localTreeConst b c₀ C₀ q N ≠ ⊤ := (localTreeConst_lt_top hC₀ hq N).ne
  set bN : ℝ := (localTreeConst b c₀ C₀ q N).toReal
  have hKnonneg : 0 ≤ M * bN := mul_nonneg hMpos.le ENNReal.toReal_nonneg
  have hle : localTreeConst b c₀ C₀ q N ≤
      ENNReal.ofReal C + ENNReal.ofReal ε * ENNReal.ofReal (M * bN) :=
    localTreeConst_le fun 𝒟 J 𝒯 h𝒯 hN ker hker f₁ f₂ f₃ f₄ hf hfn ↦
      hC N (M * bN) hKnonneg (global_maximal_bound_of_localTreeConst hC₀ hq N)
        𝒟 J 𝒯 h𝒯 hN ker hker f₁ f₂ f₃ f₄ hf hfn
  have hle_real : bN ≤ C + ε * (M * bN) := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp <| by
    rwa [ENNReal.ofReal_toReal hBtop, ENNReal.ofReal_add hCpos.le (mul_nonneg hε_pos.le hKnonneg),
      ENNReal.ofReal_mul hε_pos.le]
  rw [← ENNReal.ofReal_toReal hBtop]; exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-- Local `3/4`-sparse domination on finite rooted subtrees from
`HasNormalizedLocalTrilinearBound`. -/
theorem local_sparse_domination_of_normalized {b : ℕ} {c₀ C₀ q : ℝ} (hC₀ : 0 ≤ C₀) (hq : 2 ≤ q)
    (hnorm : HasNormalizedLocalTrilinearBound b c₀ C₀ q) :
    ∃ C > 0, ∀ (𝒟 : DyadicLattice b) (J : Set ℝ) (𝒯 : Finset (Set ℝ)), IsFiniteRootedSubtree 𝒟 J 𝒯 →
      ∀ (ker : Set ℝ → ℝ × ℝ → ℝ), (∀ I ∈ 𝒯, IsAdmissibleTrilinearKernel c₀ C₀ I (ker I)) →
      ∀ (f₁ f₂ f₃ f₄ : ℝ → ℝ),
        (AEMeasurable f₁ volume ∧ AEMeasurable f₂ volume ∧
         AEMeasurable f₃ volume ∧ AEMeasurable f₄ volume) →
        (intervalLpAvg q f₁ J ≠ ⊤ ∧ intervalLpAvg q f₂ J ≠ ⊤ ∧
         intervalLpAvg q f₃ J ≠ ⊤ ∧ intervalLpAvg q f₄ J ≠ ⊤) →
        ∃ 𝒮 : Finset (Set ℝ), 𝒮 ⊆ 𝒯 ∧ IsSparseIntervalFamily (3 / 4) (𝒮 : Set (Set ℝ)) ∧
          ∑ I ∈ 𝒯, volume I * ‖admissibleTrilinearForm (ker I) f₁ f₂ f₃ f₄‖ₑ ≤
            ENNReal.ofReal C * quadSparseForm q (𝒮 : Set (Set ℝ)) f₁ f₂ f₃ f₄ := by
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) hq
  obtain ⟨B, hBpos, hB⟩ := uniform_local_trilinear_bound_of_normalized hC₀ hq hnorm
  refine ⟨B * stoppingThreshold q ^ 4, mul_pos hBpos (pow_pos (stoppingThreshold_pos q) 4), ?_⟩
  intro 𝒟 J 𝒯 h𝒯 ker hker f₁ f₂ f₃ f₄ hf hfin
  obtain ⟨N, hN⟩ := exists_hasScaleSpread (fun I hI ↦ (h𝒯.2.1 I hI).1)
  obtain ⟨𝒮, h𝒮sub, hsparse, hdom⟩ :=
    local_sparse_domination_of_local_bound hC₀ hq0 h𝒯 hN Subset.rfl hker hf hfin
  refine ⟨𝒮, h𝒮sub, hsparse, ?_⟩
  rw [quadSparseForm_coe_finset, ENNReal.ofReal_mul hBpos.le,
    ENNReal.ofReal_pow (stoppingThreshold_pos q).le]
  exact hdom.trans (mul_le_mul_left (mul_le_mul_left (hB N) _) _)

/-- Local `3/4`-sparse domination on arbitrary finite dyadic collections from
`HasNormalizedLocalTrilinearBound`. -/
theorem local_sparse_domination_finset_of_normalized {b : ℕ} {c₀ C₀ q : ℝ} (hC₀ : 0 ≤ C₀)
    (hq : 2 ≤ q) (hnorm : HasNormalizedLocalTrilinearBound b c₀ C₀ q) :
    ∃ C > 0, ∀ (𝒟 : DyadicLattice b) (ℱ : Finset (Set ℝ)), (∀ I ∈ ℱ, I ∈ 𝒟.intervals) →
      ∀ (ker : Set ℝ → ℝ × ℝ → ℝ), (∀ I ∈ ℱ, IsAdmissibleTrilinearKernel c₀ C₀ I (ker I)) →
      ∀ (f₁ f₂ f₃ f₄ : ℝ → ℝ),
        (AEMeasurable f₁ volume ∧ AEMeasurable f₂ volume ∧
         AEMeasurable f₃ volume ∧ AEMeasurable f₄ volume) →
        (∀ Q ∈ 𝒟.intervals, intervalLpAvg q f₁ Q ≠ ⊤ ∧ intervalLpAvg q f₂ Q ≠ ⊤ ∧
          intervalLpAvg q f₃ Q ≠ ⊤ ∧ intervalLpAvg q f₄ Q ≠ ⊤) →
        ∃ 𝒮 : Finset (Set ℝ), (∀ Q ∈ 𝒮, Q ∈ 𝒟.intervals) ∧
          IsSparseIntervalFamily (3 / 4) (𝒮 : Set (Set ℝ)) ∧
          ∑ I ∈ ℱ, volume I * ‖admissibleTrilinearForm (ker I) f₁ f₂ f₃ f₄‖ₑ ≤
            ENNReal.ofReal C * quadSparseForm q (𝒮 : Set (Set ℝ)) f₁ f₂ f₃ f₄ := by
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) hq
  obtain ⟨B, hBpos, hB⟩ := uniform_local_trilinear_bound_of_normalized hC₀ hq hnorm
  refine ⟨B * stoppingThreshold q ^ 4, mul_pos hBpos (pow_pos (stoppingThreshold_pos q) 4), ?_⟩
  intro 𝒟 ℱ hℱ ker hker f₁ f₂ f₃ f₄ hf hloc
  obtain ⟨N, hN⟩ := exists_hasScaleSpread hℱ
  obtain ⟨𝒮, h𝒮𝒟, hsparse, hdom⟩ :=
    local_sparse_domination_finset_of_local_bound hC₀ hq0 hℱ hN hker hf hloc
  refine ⟨𝒮, h𝒮𝒟, hsparse, ?_⟩
  rw [quadSparseForm_coe_finset, ENNReal.ofReal_mul hBpos.le,
    ENNReal.ofReal_pow (stoppingThreshold_pos q).le]
  exact hdom.trans (mul_le_mul_left (mul_le_mul_left (hB N) _) _)

end Absorption

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness: concrete $b$-adic lattice exists for every `2 ≤ b`. -/
theorem exists_dyadicLattice {b : ℕ} (hb : 2 ≤ b) : Nonempty (DyadicLattice b) :=
  ⟨standardDyadicLattice b hb⟩

/-- Positive witness: `{[0, 1), [1, 2)}` is a nontrivial `3/4`-sparse interval family. -/
theorem exists_isSparseIntervalFamily :
    ∃ S : Set (Set ℝ), S.Nonempty ∧ IsSparseIntervalFamily (3 / 4) S := by
  refine ⟨{Ico 0 1, Ico 1 2}, ⟨Ico 0 1, Or.inl rfl⟩, fun I ↦ I.1, fun I ↦ ⟨Subset.rfl, ?_,
    (mul_le_mul_left (ENNReal.ofReal_le_one.mpr (by norm_num)) _).trans_eq (one_mul _)⟩,
    fun I J hne ↦ ?_⟩
  · dsimp only; rcases I.2 with h | h <;> [rw [h]; rw [mem_singleton_iff.mp h]] <;>
      exact measurableSet_Ico
  · rw [Function.onFun]; rcases I.2 with hI | hI <;> rcases J.2 with hJ | hJ
    · exact absurd (Subtype.ext (hI.trans hJ.symm)) hne
    · rw [hI, mem_singleton_iff.mp hJ]; exact disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.1 h1.2
    · rw [mem_singleton_iff.mp hI, hJ]; exact disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.1 h2.2
    · exact absurd (Subtype.ext <| (mem_singleton_iff.mp hI).trans (mem_singleton_iff.mp hJ).symm)
        hne

/-- Negative witness: the nested family `{[0, 1), [0, 2/3)}` is not `3/4`-sparse. -/
theorem exists_not_isSparseIntervalFamily :
    ∃ S : Set (Set ℝ), S.Nonempty ∧ ¬ IsSparseIntervalFamily (3 / 4) S := by
  let I₁ : Set ℝ := Ico 0 1; let I₂ : Set ℝ := Ico 0 (2 / 3)
  have hne : I₁ ≠ I₂ := fun h ↦ by
    have : (3 / 4 : ℝ) ∈ I₁ := ⟨by norm_num, by norm_num⟩; rw [h] at this; linarith [this.2]
  refine ⟨{I₁, I₂}, ⟨I₁, Or.inl rfl⟩, fun ⟨E, hE, hdisj⟩ ↦ ?_⟩
  let a : ({I₁, I₂} : Set (Set ℝ)) := ⟨I₁, Or.inl rfl⟩
  let b : ({I₁, I₂} : Set (Set ℝ)) := ⟨I₂, Or.inr rfl⟩
  have hv1 : volume I₁ = 1 := by simp [I₁]
  have hv2 : volume I₂ = ENNReal.ofReal (2 / 3) := by simp [I₂]
  have hvol_le : volume (E a) + volume (E b) ≤ volume I₁ := by
    rw [← measure_union (hdisj fun h ↦ hne (congrArg Subtype.val h)) (hE b).2.1]
    exact measure_mono (union_subset (hE a).1
      ((hE b).1.trans fun _ hx ↦ ⟨hx.1, by linarith [hx.2]⟩))
  have hgt : ENNReal.ofReal (5 / 4) ≤ 1 := by
    calc ENNReal.ofReal (5 / 4)
        = ENNReal.ofReal (3 / 4) * volume I₁ + ENNReal.ofReal (3 / 4) * volume I₂ := by
          rw [hv1, hv2, mul_one, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      _ ≤ volume (E a) + volume (E b) := add_le_add (hE a).2.2 (hE b).2.2
      _ ≤ 1 := hv1 ▸ hvol_le
  exact not_lt_of_ge hgt (by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))

/-- Positive witness: the zero kernel is an admissible trilinear kernel on `[0, 1)`. -/
theorem exists_isAdmissibleTrilinearKernel :
    ∃ K : ℝ × ℝ → ℝ, IsAdmissibleTrilinearKernel (1 / 4) 1 (Ico 0 1) K :=
  ⟨0, isAdmissibleTrilinearKernel_zero zero_le_one (Ico 0 1)⟩

private lemma contDiff_iteratedDeriv_partition (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv k gevreyPartition) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using contDiff_gevreyPartition
  | succ k ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2

private lemma partialT_iterate_witness (β : ℕ) :
    partialT^[β] (fun p : ℝ × ℝ ↦ (64 : ℝ)⁻¹ * gevreyFourMarginalKernel (p.1 - 20) p.2) =
      fun p : ℝ × ℝ ↦ (64 : ℝ)⁻¹ *
        iteratedDeriv β (fun s : ℝ ↦ gevreyFourMarginalKernel (p.1 - 20) s) p.2 := by
  induction β with
  | zero => ext p; simp [iteratedDeriv_zero]
  | succ β ih =>
    rw [iterate_succ_apply', ih]; ext ⟨x, t⟩
    rw [partialT_def, deriv_const_mul_field, iteratedDeriv_succ]

private lemma partialX_iterate_witness (β α : ℕ) :
    partialX^[α] (fun p : ℝ × ℝ ↦ (64 : ℝ)⁻¹ *
        iteratedDeriv β (fun s : ℝ ↦ gevreyFourMarginalKernel (p.1 - 20) s) p.2) =
      fun p : ℝ × ℝ ↦ (64 : ℝ)⁻¹ *
        iteratedDeriv α (fun X : ℝ ↦ iteratedDeriv β (fun s ↦ gevreyFourMarginalKernel X s) p.2)
          (p.1 - 20) := by
  induction α with
  | zero => ext p; simp [iteratedDeriv_zero]
  | succ α ih =>
    rw [iterate_succ_apply', ih]; ext ⟨x, t⟩; rw [partialX_def, deriv_const_mul_field]; dsimp only
    have hcd : ContDiff ℝ (⊤ : ℕ∞)
        (fun X : ℝ ↦ iteratedDeriv β (fun s : ℝ ↦ gevreyFourMarginalKernel X s) t) := by
      rw [show (fun X : ℝ ↦ iteratedDeriv β (fun s : ℝ ↦ gevreyFourMarginalKernel X s) t) =
          fun X : ℝ ↦ gevreyPartition X * iteratedDeriv (β + 4) gevreyOddCubic t -
            6 * iteratedDeriv 1 gevreyPartition X * iteratedDeriv (β + 3) gevreyOddCubic t +
            11 * iteratedDeriv 2 gevreyPartition X * iteratedDeriv (β + 2) gevreyOddCubic t -
            6 * iteratedDeriv 3 gevreyPartition X * iteratedDeriv (β + 1) gevreyOddCubic t by
        ext X; simpa only [iteratedDeriv_zero, zero_add] using
          iteratedDeriv_gevreyFourMarginalKernel 0 β X t]
      exact (((contDiff_gevreyPartition.mul contDiff_const).sub
        ((contDiff_const.mul (contDiff_iteratedDeriv_partition 1)).mul contDiff_const)).add
        ((contDiff_const.mul (contDiff_iteratedDeriv_partition 2)).mul contDiff_const)).sub
        ((contDiff_const.mul (contDiff_iteratedDeriv_partition 3)).mul contDiff_const)
    have hdiff := hcd.differentiable_iteratedDeriv α
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top α)) (x - 20)
    have hd := (hdiff.hasDerivAt.comp x ((hasDerivAt_id x).sub_const (20 : ℝ))).deriv
    simp only [Function.comp_def, id_eq, mul_one] at hd; rw [hd, iteratedDeriv_succ]

/-- Positive nonzero witness: there exists a nonzero smooth compactly supported kernel satisfying
`IsAdmissibleTrilinearKernel (1 / 4) C₀ (Ico 0 64) K`. -/
theorem exists_nonzero_isAdmissibleTrilinearKernel :
    ∃ (C₀ : ℝ) (K : ℝ × ℝ → ℝ),
      0 ≤ C₀ ∧ (∃ p, K p ≠ 0) ∧ IsAdmissibleTrilinearKernel (1 / 4) C₀ (Ico 0 64) K := by
  obtain ⟨C₁, hC₁pos, hC₁bd⟩ := exists_gevrey_bound_gevreyFourMarginalKernel
  let C₀ : ℝ := max (64 * C₁) 3
  have hC₀_ge : (3 : ℝ) ≤ C₀ := le_max_right _ _; have h64C₁ : 64 * C₁ ≤ C₀ := le_max_left _ _
  let K : ℝ × ℝ → ℝ := fun p ↦ (64 : ℝ)⁻¹ * gevreyFourMarginalKernel (p.1 - 20) p.2
  refine ⟨C₀, K, by positivity, ?_, ?_⟩
  · have hW : ∃ q : ℝ × ℝ, gevreyFourMarginalKernel q.1 q.2 ≠ 0 := by
      by_contra hzero; push Not at hzero
      have hrec := integral_Ioi_tsum_gevreyFourMarginalKernel_div_sq 0 (t := 1) one_ne_zero
      rw [show (fun a : ℝ ↦ (∑' m : ℤ, gevreyFourMarginalKernel (0 / a - m) (1 / a)) / a ^ 2) =
          fun _ ↦ 0 from funext fun a ↦ by
        rw [show (fun m : ℤ ↦ gevreyFourMarginalKernel (0 / a - m) (1 / a)) = fun _ ↦ 0 from
          funext fun m ↦ hzero (0 / a - m, 1 / a), tsum_zero, zero_div],
        integral_zero] at hrec; norm_num at hrec
    obtain ⟨⟨X, S⟩, hXS⟩ := hW; exact ⟨(X + 20, S), by simp [K, add_sub_cancel_right, hXS]⟩
  · have hvol : (volume (Ico (0 : ℝ) 64)).toReal = 64 := by simp
    have hsupp : Function.support K ⊆ Icc (20 : ℝ) 22 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2) := fun p hp ↦ by
      have hp' : gevreyFourMarginalKernel (p.1 - 20) p.2 ≠ 0 :=
        fun h0 ↦ (Function.mem_support.mp hp) (by simp [K, h0])
      obtain ⟨hx, hs⟩ := mem_Icc_of_gevreyFourMarginalKernel_ne_zero hp'
      exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hs⟩
    have hcdK : ContDiff ℝ (⊤ : ℕ∞) K := by
      have hX : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ p.1 - (20 : ℝ)) :=
        contDiff_fst.sub contDiff_const
      have hω : ∀ k, ContDiff ℝ (⊤ : ℕ∞)
          (fun p : ℝ × ℝ ↦ iteratedDeriv k gevreyPartition (p.1 - 20)) :=
        fun k ↦ (contDiff_iteratedDeriv_partition k).comp hX
      have hφ : ∀ k, ContDiff ℝ (⊤ : ℕ∞)
          (fun p : ℝ × ℝ ↦ iteratedDeriv k gevreyOddCubic p.2) := fun k ↦ by
        have hck : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv k gevreyOddCubic) := by
          induction k with
          | zero => simpa only [iteratedDeriv_zero] using contDiff_gevreyOddCubic
          | succ m ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2
        exact hck.comp contDiff_snd
      have hfn : K = fun p : ℝ × ℝ ↦ (64 : ℝ)⁻¹ *
          (gevreyPartition (p.1 - 20) * iteratedDeriv 4 gevreyOddCubic p.2 -
            6 * iteratedDeriv 1 gevreyPartition (p.1 - 20) * iteratedDeriv 3 gevreyOddCubic p.2 +
            11 * iteratedDeriv 2 gevreyPartition (p.1 - 20) * iteratedDeriv 2 gevreyOddCubic p.2 -
            6 * iteratedDeriv 3 gevreyPartition (p.1 - 20) * iteratedDeriv 1 gevreyOddCubic p.2) :=
        funext fun p ↦ by dsimp only [K]; rw [gevreyFourMarginalKernel_def]
      rw [hfn]; exact contDiff_const.mul (((((contDiff_gevreyPartition.comp hX).mul (hφ 4)).sub
        ((contDiff_const.mul (hω 1)).mul (hφ 3))).add
        ((contDiff_const.mul (hω 2)).mul (hφ 2))).sub ((contDiff_const.mul (hω 3)).mul (hφ 1)))
    rw [isAdmissibleTrilinearKernel_iff]
    refine ⟨hcdK, HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc.prod isCompact_Icc) hsupp, ?_, ?_, ?_⟩
    · have htsupp := closure_minimal hsupp (isClosed_Icc.prod isClosed_Icc)
      intro p hp j; obtain ⟨⟨hx1, hx2⟩, ⟨ht1, ht2⟩⟩ := htsupp hp
      have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg j.val
      have hj3 : (j.val : ℝ) ≤ 3 := by exact_mod_cast (by omega : j.val ≤ 3)
      refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩; rw [hvol, frontier_Ico (by norm_num)]
      by_contra hlt; push Not at hlt
      obtain ⟨y, hy | hy, hdy⟩ := (Metric.infDist_lt_iff ⟨0, Or.inl rfl⟩).mp hlt
      · rw [Real.dist_eq, hy] at hdy; nlinarith [le_abs_self (p.1 + (j.val : ℝ) * p.2 - 0)]
      · rw [Real.dist_eq, mem_singleton_iff.mp hy] at hdy
        nlinarith [neg_le_abs (p.1 + (j.val : ℝ) * p.2 - 64)]
    · intro j u; simp only [K, integral_const_mul]
      rw [show (fun t : ℝ ↦ gevreyFourMarginalKernel (u - (j.val : ℝ) * t - 20) t) =
          fun t : ℝ ↦ gevreyFourMarginalKernel ((u - 20) - (j.val : ℝ) * t) t by ext t; ring_nf,
        integral_gevreyFourMarginalKernel_line j (u - 20), mul_zero]
    · intro α β p
      rw [partialDeriv_def, partialT_iterate_witness β, partialX_iterate_witness β α, hvol]
      dsimp only; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 64⁻¹)]
      let n : ℕ := α + β; have hn_cast : (n : ℝ) = (α : ℝ) + (β : ℝ) := Nat.cast_add α β
      have hfac_nat : n.factorial ≤ (n + 2) ^ n := by
        induction n with
        | zero => simp
        | succ m ih =>
          rw [Nat.factorial_succ, pow_succ']
          exact Nat.mul_le_mul (by omega) (ih.trans (Nat.pow_le_pow_left (by omega) m))
      have hfac2 : ((n.factorial : ℝ) ^ (2 : ℝ)) ≤ (C₀ * (n + 2)) ^ (2 * n) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        calc (n.factorial : ℝ) ^ 2
            ≤ (((n : ℝ) + 2) ^ n) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hfac_nat) 2
          _ = ((n : ℝ) + 2) ^ (2 * n) := by rw [← pow_mul, mul_comm]
          _ ≤ (C₀ * (n + 2)) ^ (2 * n) :=
              pow_le_pow_left₀ (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) _
      have hrpow64 : (64 : ℝ) ^ (-(2 + (α : ℝ) + (β : ℝ))) = (64 : ℝ)⁻¹ ^ (n + 2) := by
        rw [show -(2 + (α : ℝ) + (β : ℝ)) = -(((n + 2 : ℕ) : ℝ)) by
              rw [Nat.cast_add, hn_cast]; ring,
          Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
      have h64_ge : (64 : ℝ)⁻¹ ≤ 64 ^ (n + 1) * (64 : ℝ)⁻¹ ^ (n + 2) := by
        rw [pow_succ (64 : ℝ)⁻¹ (n + 1), ← mul_assoc, ← mul_pow,
          mul_inv_cancel₀ (by norm_num), one_pow, one_mul]
      have hDCpow : (64 * C₁) ^ (n + 1) ≤ (C₀ * (n + 2)) ^ (n + 1) :=
        pow_le_pow_left₀ (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) _
      have hrpow_step : (C₀ * (n + 2)) ^ (((3 * n + 1 : ℕ) : ℝ)) ≤
          (C₀ * (n + 2)) ^ (C₀ * (n + 2)) :=
        Real.rpow_le_rpow_of_exponent_le (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
          (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n])
      rw [hrpow64]
      calc (64 : ℝ)⁻¹ * |iteratedDeriv α
              (fun X ↦ iteratedDeriv β (fun s ↦ gevreyFourMarginalKernel X s) p.2) (p.1 - 20)|
          ≤ (64 : ℝ) ^ (n + 1) * (64 : ℝ)⁻¹ ^ (n + 2) *
              (C₁ ^ (n + 1) * ((n.factorial : ℝ) ^ (2 : ℝ))) :=
            mul_le_mul h64_ge (hC₁bd α β (p.1 - 20) p.2) (abs_nonneg _) (by positivity)
        _ = ((64 * C₁) ^ (n + 1) * ((n.factorial : ℝ) ^ (2 : ℝ))) * (64 : ℝ)⁻¹ ^ (n + 2) := by
            rw [mul_pow]; ring
        _ ≤ ((C₀ * (n + 2)) ^ (n + 1) * (C₀ * (n + 2)) ^ (2 * n)) * (64 : ℝ)⁻¹ ^ (n + 2) := by
            gcongr
        _ = (C₀ * (n + 2)) ^ (((3 * n + 1 : ℕ) : ℝ)) * (64 : ℝ)⁻¹ ^ (n + 2) := by
            rw [← pow_add, show n + 1 + 2 * n = 3 * n + 1 by omega, Real.rpow_natCast]
        _ ≤ (C₀ * (n + 2)) ^ (C₀ * (n + 2)) * (64 : ℝ)⁻¹ ^ (n + 2) := by gcongr
        _ = (C₀ * ((α : ℝ) + (β : ℝ) + 2)) ^ (C₀ * ((α : ℝ) + (β : ℝ) + 2)) *
              (64 : ℝ)⁻¹ ^ (n + 2) := by rw [hn_cast]

/-- Negative witness: the constant kernel `1` is not admissible on `[0, 1)` (lacks compact
support). -/
theorem not_isAdmissibleTrilinearKernel_const_one :
    ¬ IsAdmissibleTrilinearKernel (1 / 4) 1 (Ico 0 1) (fun _ ↦ 1) := by
  rw [isAdmissibleTrilinearKernel_iff]; rintro ⟨_, hcomp, _⟩
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := ((0 : ℝ), (0 : ℝ))).mp
    hcomp.isCompact.isBounded
  have hmem : (max R 0 + 1, (0 : ℝ)) ∈ tsupport (fun _ : ℝ × ℝ ↦ (1 : ℝ)) :=
    subset_tsupport _ one_ne_zero
  have hd := Metric.mem_closedBall.mp (hR hmem)
  rw [Prod.dist_eq, Real.dist_eq, sub_zero, dist_self, max_eq_left (abs_nonneg _),
    abs_of_pos (by positivity)] at hd; linarith [le_max_left R 0]

/-- Positive nontrivial witness: the 3-element dyadic tree `{[0, 1), [0, 1/2), [1/2, 1)}` is a
finite rooted subtree of `standardDyadicLattice 2` with root `[0, 1)`. -/
theorem isFiniteRootedSubtree_three_elem :
    let 𝒟 := standardDyadicLattice 2 le_rfl
    IsFiniteRootedSubtree 𝒟 (𝒟.interval 0 0)
      {𝒟.interval 0 0, 𝒟.interval (-1) 0, 𝒟.interval (-1) 1} := by
  let 𝒟 := standardDyadicLattice 2 le_rfl
  change IsFiniteRootedSubtree 𝒟 (𝒟.interval 0 0)
    {𝒟.interval 0 0, 𝒟.interval (-1) 0, 𝒟.interval (-1) 1}
  have h00 : 𝒟.interval 0 0 = Ico (0 : ℝ) 1 := by
    simp [𝒟, DyadicLattice.interval_def, DyadicLattice.left_def, DyadicLattice.right_def,
      DyadicLattice.len_def]
  have hm10 : 𝒟.interval (-1) 0 = Ico (0 : ℝ) (1 / 2) := by
    simp [𝒟, DyadicLattice.interval_def, DyadicLattice.left_def, DyadicLattice.right_def,
      DyadicLattice.len_def]
  have hm11 : 𝒟.interval (-1) 1 = Ico (1 / 2 : ℝ) 1 := by
    simp [𝒟, DyadicLattice.interval_def, DyadicLattice.left_def, DyadicLattice.right_def,
      DyadicLattice.len_def]; norm_num
  rw [isFiniteRootedSubtree_iff]; refine ⟨by simp, fun I hI ↦ ?_, fun I hI K hK hIK hKJ ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hI; rcases hI with rfl | rfl | rfl
    · exact ⟨𝒟.interval_mem_intervals 0 0, Subset.rfl⟩
    · exact ⟨𝒟.interval_mem_intervals (-1) 0, fun x hx ↦ by
        rw [hm10] at hx; rw [h00]; exact ⟨hx.1, by linarith [hx.2]⟩⟩
    · exact ⟨𝒟.interval_mem_intervals (-1) 1, fun x hx ↦ by
        rw [hm11] at hx; rw [h00]; exact ⟨by linarith [hx.1], hx.2⟩⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hI
    have hgenI : -1 ≤ 𝒟.genOf I := by rcases hI with rfl | rfl | rfl <;> simp [𝒟.genOf_interval]
    have hI𝒟 : I ∈ 𝒟.intervals := by
      rcases hI with rfl | rfl | rfl <;> exact 𝒟.interval_mem_intervals _ _
    have hgenK_ge := hgenI.trans (𝒟.genOf_le_of_subset hI𝒟 hK hIK)
    have hgenK_le : 𝒟.genOf K ≤ 0 := by
      simpa [𝒟.genOf_interval] using 𝒟.genOf_le_of_subset hK (𝒟.interval_mem_intervals 0 0) hKJ
    rcases (by omega : 𝒟.genOf K = 0 ∨ 𝒟.genOf K = -1) with hg0 | hgm1
    · rw [𝒟.eq_of_subset_of_genOf_eq hK (𝒟.interval_mem_intervals 0 0) hKJ
        (by rw [hg0, 𝒟.genOf_interval])]; simp
    · have hId : K = 𝒟.interval (-1) (𝒟.idxOf K) := by
        conv_lhs => rw [← 𝒟.interval_genOf_idxOf hK, hgm1]
      have hleft_mem : 𝒟.left (-1) (𝒟.idxOf K) ∈ Ico (0 : ℝ) 1 :=
        (hId ▸ h00 ▸ hKJ) (left_mem_Ico.mpr (𝒟.left_lt_right _ _))
      rw [show 𝒟.left (-1) (𝒟.idxOf K) = (2 : ℝ)⁻¹ * (𝒟.idxOf K : ℝ) by
        simp [𝒟, DyadicLattice.left_def, DyadicLattice.len_def], mem_Ico] at hleft_mem
      have hk0 : (0 : ℤ) ≤ 𝒟.idxOf K := by exact_mod_cast (by linarith : (0 : ℝ) ≤ 𝒟.idxOf K)
      have hk2 : 𝒟.idxOf K < 2 := by exact_mod_cast (by linarith : (𝒟.idxOf K : ℝ) < 2)
      rcases (by omega : 𝒟.idxOf K = 0 ∨ 𝒟.idxOf K = 1) with hk | hk <;> (rw [hId, hk]; simp)

/-- Negative witness: `{[0, 1), [0, 1/4)}` is not a finite rooted subtree of
`standardDyadicLattice 2` because it omits the intermediate interval `[0, 1/2)`. -/
theorem not_isFiniteRootedSubtree_skip_gen :
    ¬ IsFiniteRootedSubtree (standardDyadicLattice 2 le_rfl) (Ico 0 1)
      {Ico (0 : ℝ) 1, Ico (0 : ℝ) (1 / 4)} := by
  let 𝒟 := standardDyadicLattice 2 le_rfl; rw [isFiniteRootedSubtree_iff]; rintro ⟨_, _, hanc⟩
  have hm10 : 𝒟.interval (-1) 0 = Ico (0 : ℝ) (1 / 2) := by
    simp [𝒟, DyadicLattice.interval_def, DyadicLattice.left_def, DyadicLattice.right_def,
      DyadicLattice.len_def]
  have hmem := hanc (Ico 0 (1 / 4)) (by simp) (Ico 0 (1 / 2))
    (hm10 ▸ 𝒟.interval_mem_intervals (-1) 0)
    (fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩) (fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩)
  rcases Finset.mem_insert.mp hmem with h1 | h2
  · have : (3 / 4 : ℝ) ∈ Ico (0 : ℝ) (1 / 2) := h1 ▸ ⟨by norm_num, by norm_num⟩; linarith [this.2]
  · have : (3 / 8 : ℝ) ∈ Ico (0 : ℝ) (1 / 4) :=
      Finset.mem_singleton.mp h2 ▸ ⟨by norm_num, by norm_num⟩; linarith [this.2]

/-- Positive witness: `{[0, 1), [0, 1/2)}` has dyadic scale spread `1`. -/
theorem hasScaleSpread_two_one_pair :
    HasScaleSpread 2 1 {Ico (0 : ℝ) 1, Ico (0 : ℝ) (1 / 2)} := by
  rw [hasScaleSpread_iff]; intro I hI J hJ
  have hv1 : volume (Ico (0 : ℝ) 1) = 1 := by simp
  have hv2 : volume (Ico (0 : ℝ) (1 / 2)) = ENNReal.ofReal (1 / 2) := by simp
  have hcast : ((2 : ℕ) : ℝ≥0∞) ^ 1 = 2 := by simp
  have h2half : ((2 : ℕ) : ℝ≥0∞) ^ 1 * ENNReal.ofReal (1 / 2) = 1 := by
    rw [hcast, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  simp only [Finset.mem_insert, Finset.mem_singleton] at hI hJ
  rcases hI with rfl | rfl <;> rcases hJ with rfl | rfl
  · rw [hv1, hcast]; norm_num
  · rw [hv1, hv2, hcast, mul_one, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · rw [hv1, hv2, h2half]
  · rw [hv2, h2half]; exact ENNReal.ofReal_le_one.mpr (by norm_num)

/-- Negative witness: `{[0, 1), [0, 1/2)}` does not have dyadic scale spread `0`. -/
theorem not_hasScaleSpread_two_zero_pair :
    ¬ HasScaleSpread 2 0 {Ico (0 : ℝ) 1, Ico (0 : ℝ) (1 / 2)} := by
  rw [hasScaleSpread_iff]; intro h
  have hle := h (Ico 0 (1 / 2)) (by simp) (Ico 0 1) (by simp)
  rw [Real.volume_Ico, Real.volume_Ico, pow_zero, one_mul] at hle
  exact not_lt_of_ge hle ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1 - 0)).mpr
    (by norm_num))

private lemma eq_zero_of_isAdmissibleTrilinearKernel_one {C₀ a c : ℝ} (hac : a < c)
    {K : ℝ × ℝ → ℝ} (hK : IsAdmissibleTrilinearKernel 1 C₀ (Ico a c) K) : K = 0 := by
  rw [isAdmissibleTrilinearKernel_iff] at hK; ext p; by_contra hp
  have hm := hK.2.2.1 p (subset_tsupport K hp) 0
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero] at hm
  rw [Real.volume_Ico, ENNReal.toReal_ofReal (by linarith), one_mul, frontier_Ico hac] at hm
  have hd_a := Metric.infDist_le_dist_of_mem (x := p.1) (s := {a, c}) (Or.inl rfl)
  have hd_c := Metric.infDist_le_dist_of_mem (x := p.1) (s := {a, c}) (Or.inr (mem_singleton c))
  rw [Real.dist_eq, abs_of_nonneg (by linarith [hm.1.1])] at hd_a
  rw [Real.dist_eq, abs_of_nonpos (by linarith [hm.1.2])] at hd_c; linarith

/-- Positive witness: at margin parameter `c₀ = 1`, every interval `Ico a c` (`a < c`) has radius
`(c - a) / 2 < 1 * (c - a)`, so every admissible kernel vanishes and `HasGlobalMaximalBound`
holds. -/
theorem hasGlobalMaximalBound_margin_one : HasGlobalMaximalBound 2 1 1 2 0 1 := by
  rw [hasGlobalMaximalBound_iff]; intro 𝒟 ℱ hℱ _ ker hker _ _ _ _ _ _ _
  have hzero : ∀ I ∈ ℱ, ker I = 0 := fun I hI ↦ by
    obtain ⟨a, c, hac, rfl⟩ := 𝒟.exists_Ico_of_mem_intervals (hℱ I hI)
    exact eq_zero_of_isAdmissibleTrilinearKernel_one hac (hker _ hI)
  rw [Finset.sum_eq_zero fun I hI ↦ by simp [hzero I hI]]; exact zero_le

/-- Positive witness: at margin parameter `c₀ = 1`, `HasNormalizedLocalTrilinearBound 2 1 1 2`
holds unconditionally under standard Lean axioms. -/
theorem hasNormalizedLocalTrilinearBound_margin_one :
    HasNormalizedLocalTrilinearBound 2 1 1 2 := by
  rw [hasNormalizedLocalTrilinearBound_iff]
  refine ⟨1, zero_lt_one, fun _ _ _ ↦ ⟨1, zero_lt_one, fun _ _ _ _ 𝒟 _ 𝒯 h𝒯 _ ker hker
      _ _ _ _ _ _ ↦ ?_⟩⟩
  have hzero : ∀ I ∈ 𝒯, ker I = 0 := fun I hI ↦ by
    obtain ⟨a, c, hac, rfl⟩ := 𝒟.exists_Ico_of_mem_intervals (h𝒯.2.1 I hI).1
    exact eq_zero_of_isAdmissibleTrilinearKernel_one hac (hker _ hI)
  rw [Finset.sum_eq_zero fun I hI ↦ by simp [hzero I hI]]; exact zero_le

private theorem exists_admissibleTrilinearForm_ne_zero {K : ℝ × ℝ → ℝ}
    (hcont : Continuous K) (hp₀ : ∃ p, K p ≠ 0) :
    ∃ g₁ g₂ g₃ g₄ : ℝ → ℝ,
      (AEMeasurable g₁ volume ∧ AEMeasurable g₂ volume ∧
       AEMeasurable g₃ volume ∧ AEMeasurable g₄ volume) ∧
      (HasCompactSupport g₁ ∧ HasCompactSupport g₂ ∧
       HasCompactSupport g₃ ∧ HasCompactSupport g₄) ∧
      (∀ q : ℝ, 0 < q → ∫⁻ x, ‖g₁ x‖ₑ ^ q ∂volume < ⊤ ∧ ∫⁻ x, ‖g₂ x‖ₑ ^ q ∂volume < ⊤ ∧
        ∫⁻ x, ‖g₃ x‖ₑ ^ q ∂volume < ⊤ ∧ ∫⁻ x, ‖g₄ x‖ₑ ^ q ∂volume < ⊤) ∧
      admissibleTrilinearForm K g₁ g₂ g₃ g₄ ≠ 0 := by
  obtain ⟨⟨x₀, t₀⟩, hK₀⟩ := hp₀
  obtain ⟨t₁, ht₁, hK₁⟩ : ∃ t₁ : ℝ, t₁ ≠ 0 ∧ K (x₀, t₁) ≠ 0 := by
    by_cases ht₀ : t₀ ≠ 0; · exact ⟨t₀, ht₀, hK₀⟩
    · push Not at ht₀; subst ht₀
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp
        (isOpen_ne.preimage (hcont.comp (continuous_const.prodMk continuous_id))) 0 hK₀
      exact ⟨r / 2, by positivity, hsub <| by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith⟩
  let c : ℝ := |K (x₀, t₁)| / 2; have hc_pos : 0 < c := half_pos (abs_pos.mpr hK₁)
  obtain ⟨η, hη_pos, hball⟩ := Metric.isOpen_iff.mp
    ((Metric.isOpen_ball (x := K (x₀, t₁)) (ε := c)).preimage hcont) (x₀, t₁) (by simp [hc_pos])
  let δ : ℝ := η / 8; have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  let U : ℕ → Set ℝ := fun k ↦ Ioo (x₀ + (k : ℝ) * t₁ - δ) (x₀ + (k : ℝ) * t₁ + δ)
  let g : ℕ → ℝ → ℝ := fun k ↦ (U k).indicator (fun _ ↦ 1)
  have hmeas : ∀ k, AEMeasurable (g k) volume :=
    fun _ ↦ (measurable_const.indicator measurableSet_Ioo).aemeasurable
  have hcomp : ∀ k, HasCompactSupport (g k) := fun _ ↦
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun _ hx ↦
      Ioo_subset_Icc_self (by_contra fun hnot ↦ hx (Set.indicator_of_notMem hnot _))
  have hLq : ∀ k (q : ℝ), 0 < q → ∫⁻ x, ‖g k x‖ₑ ^ q ∂volume < ⊤ := fun k q hq ↦ by
    rw [show (fun x : ℝ ↦ ‖g k x‖ₑ ^ q) = (U k).indicator (fun _ ↦ 1) by
          ext x; by_cases hx : x ∈ U k <;> simp [g, hx, ENNReal.zero_rpow_of_pos hq],
      lintegral_indicator measurableSet_Ioo, setLIntegral_one, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  refine ⟨g 0, g 1, g 2, g 3, ⟨hmeas 0, hmeas 1, hmeas 2, hmeas 3⟩,
    ⟨hcomp 0, hcomp 1, hcomp 2, hcomp 3⟩,
    fun q hq ↦ ⟨hLq 0 q hq, hLq 1 q hq, hLq 2 q hq, hLq 3 q hq⟩, ?_⟩
  let S : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.1 ∈ U 0 ∧ p.1 + p.2 ∈ U 1 ∧ p.1 + 2 * p.2 ∈ U 2 ∧ p.1 + 3 * p.2 ∈ U 3}
  have hS_sub_ball : S ⊆ Metric.ball (x₀, t₁) η := fun p ⟨h0, h1, _, _⟩ ↦ by
    simp only [U, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul, mem_Ioo] at h0 h1
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨abs_lt.mpr ⟨by dsimp [δ] at h0; linarith, by dsimp [δ] at h0; linarith⟩,
      abs_lt.mpr ⟨by dsimp [δ] at h0 h1; linarith, by dsimp [δ] at h0 h1; linarith⟩⟩
  have hbox_sub_S : Ioo (x₀ - δ / 4) (x₀ + δ / 4) ×ˢ Ioo (t₁ - δ / 4) (t₁ + δ / 4) ⊆ S :=
    fun _ ⟨hx, ht⟩ ↦ by
      rw [mem_Ioo] at hx ht; simp only [S, U, Set.mem_ofPred_eq, mem_Ioo]; norm_num
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
        ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hlin : ∀ a : ℝ, Measurable (fun p : ℝ × ℝ ↦ p.1 + a * p.2) :=
    fun _ ↦ measurable_fst.add (measurable_const.mul measurable_snd)
  have hS_meas : MeasurableSet S :=
    (measurableSet_Ioo.preimage measurable_fst).inter
      ((measurableSet_Ioo.preimage (measurable_fst.add measurable_snd)).inter
        ((measurableSet_Ioo.preimage (hlin 2)).inter (measurableSet_Ioo.preimage (hlin 3))))
  have hS_vol_lt : volume S < ⊤ := (measure_mono hS_sub_ball).trans_lt measure_ball_lt_top
  have hS_vol_pos : 0 < volume S := by
    calc (0 : ℝ≥0∞) < ENNReal.ofReal (δ / 2) * ENNReal.ofReal (δ / 2) :=
          ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
            (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      _ = volume (Ioo (x₀ - δ / 4) (x₀ + δ / 4) ×ˢ Ioo (t₁ - δ / 4) (t₁ + δ / 4)) := by
          rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
          congr 2 <;> ring
      _ ≤ volume S := measure_mono hbox_sub_S
  have hprod_ind : (fun p : ℝ × ℝ ↦
      K p * g 0 p.1 * g 1 (p.1 + p.2) * g 2 (p.1 + 2 * p.2) * g 3 (p.1 + 3 * p.2)) =
      S.indicator K := by
    ext p; by_cases hp : p ∈ S
    · rw [Set.indicator_of_mem hp]; obtain ⟨h0, h1, h2, h3⟩ := hp; simp [g, h0, h1, h2, h3]
    · rw [Set.indicator_of_notMem hp]; simp only [S, Set.mem_ofPred_eq, not_and] at hp
      by_cases h0 : p.1 ∈ U 0
      · by_cases h1 : p.1 + p.2 ∈ U 1
        · by_cases h2 : p.1 + 2 * p.2 ∈ U 2 <;> [simp [g, h0, h1, h2, hp h0 h1 h2]; simp [g, h2]]
        · simp [g, h1]
      · simp [g, h0]
  have hint_S : IntegrableOn K S volume :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall (x₀, t₁) η)).mono_set
      (hS_sub_ball.trans Metric.ball_subset_closedBall)
  rw [admissibleTrilinearForm_def, hprod_ind, integral_indicator hS_meas]
  have hpos_vol : 0 < volume.real S := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hS_vol_pos.ne' hS_vol_lt.ne
  rcases lt_trichotomy (K (x₀, t₁)) 0 with hneg | hzero | hpos
  · have hupper : ∀ p ∈ S, K p ≤ -c := fun p hp ↦ by
      have hd := Real.dist_eq (K p) (K (x₀, t₁)) ▸ Metric.mem_ball.mp (hball (hS_sub_ball hp))
      linarith [(abs_lt.mp hd).2, show c = -K (x₀, t₁) / 2 by dsimp [c]; rw [abs_of_neg hneg]]
    have hint_le := setIntegral_mono_on hint_S (integrableOn_const hS_vol_lt.ne) hS_meas hupper
    rw [setIntegral_const, smul_eq_mul] at hint_le
    exact ne_of_lt (hint_le.trans_lt (mul_neg_of_pos_of_neg hpos_vol (neg_neg_of_pos hc_pos)))
  · exact absurd hzero hK₁
  · have hlower : ∀ p ∈ S, c ≤ K p := fun p hp ↦ by
      have hd := Real.dist_eq (K p) (K (x₀, t₁)) ▸ Metric.mem_ball.mp (hball (hS_sub_ball hp))
      linarith [(abs_lt.mp hd).1, show c = K (x₀, t₁) / 2 by dsimp [c]; rw [abs_of_pos hpos]]
    have hint_ge := setIntegral_mono_on (integrableOn_const hS_vol_lt.ne) hint_S hS_meas hlower
    rw [setIntegral_const, smul_eq_mul] at hint_ge
    exact ne_of_gt ((mul_pos hpos_vol hc_pos).trans_le hint_ge)

/-- Negative witness: `HasGlobalMaximalBound 2 (1 / 4) C₀ 2 0 0` fails for the admissibility
constant `C₀ ≥ 0` of a nonzero Gevrey admissible kernel (zero constant cannot dominate a nonzero
form). -/
theorem exists_not_hasGlobalMaximalBound_zero_const :
    ∃ C₀ ≥ 0, ¬ HasGlobalMaximalBound 2 (1 / 4) C₀ 2 0 0 := by
  obtain ⟨C₀, K, hC₀, hp₀, hK⟩ := exists_nonzero_isAdmissibleTrilinearKernel
  refine ⟨C₀, hC₀, ?_⟩; rw [hasGlobalMaximalBound_iff]; intro hglob
  let 𝒟 := standardDyadicLattice 2 le_rfl
  have hI60 : 𝒟.interval 6 0 = Ico (0 : ℝ) 64 := by
    simp [𝒟, DyadicLattice.interval_def, DyadicLattice.left_def, DyadicLattice.right_def,
      DyadicLattice.len_def]; norm_num
  obtain ⟨g₁, g₂, g₃, g₄, hg_meas, hg_comp, hg_Lq, hform_ne⟩ :=
    exists_admissibleTrilinearForm_ne_zero (isAdmissibleTrilinearKernel_iff.mp hK).1.continuous hp₀
  have hspread : HasScaleSpread 2 0 {Ico (0 : ℝ) 64} := fun I hI J hJ ↦ by
    rw [Finset.mem_singleton.mp hI, Finset.mem_singleton.mp hJ, pow_zero, one_mul]
  have hbd := hglob 𝒟 {Ico 0 64}
    (fun I hI ↦ by rw [Finset.mem_singleton.mp hI, ← hI60]; exact 𝒟.interval_mem_intervals 6 0)
    hspread (fun _ ↦ K) (fun I hI ↦ by rw [Finset.mem_singleton.mp hI]; exact hK)
    g₁ g₂ g₃ g₄ hg_meas hg_comp (hg_Lq 2 (by norm_num))
  simp only [Finset.sum_singleton, ENNReal.ofReal_zero, zero_mul, nonpos_iff_eq_zero,
    mul_eq_zero, Real.volume_Ico, sub_zero] at hbd
  exact hbd.elim (fun hv0 ↦ absurd hv0 (ENNReal.ofReal_pos.mpr (by norm_num)).ne')
    (fun hf0 ↦ hform_ne (eNorm_eq_zero.mp hf0))

/-- Negative witness: `HasNormalizedLocalTrilinearBound 2 (1 / 4) C₀ 0` fails at the degenerate
exponent `q = 0` (`1 / (0 : ℝ) = 0`), because `intervalLpAvg 0 f I = 1` is scale-invariant while
`admissibleTrilinearForm` scales linearly. -/
theorem exists_not_hasNormalizedLocalTrilinearBound_zero_exp :
    ∃ C₀ ≥ 0, ¬ HasNormalizedLocalTrilinearBound 2 (1 / 4) C₀ 0 := by
  obtain ⟨C₀, K, hC₀, hp₀, hK⟩ := exists_nonzero_isAdmissibleTrilinearKernel
  refine ⟨C₀, hC₀, ?_⟩; rw [hasNormalizedLocalTrilinearBound_iff]; rintro ⟨ε₀, hε₀, hε_all⟩
  let ε : ℝ := min ε₀ 1; have hε_pos : 0 < ε := lt_min hε₀ zero_lt_one
  obtain ⟨C, hC_pos, hC⟩ := hε_all ε hε_pos (min_le_left _ _)
  have hglob1 : HasGlobalMaximalBound 2 (1 / 4) C₀ 0 0 1 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by
    simp only [show ∀ (g : ℝ → ℝ) (x : ℝ), maximalLp 0 g x = 1 from fun _ _ ↦ by
      simp [maximalLp_def], mul_one, lintegral_const, one_mul, ENNReal.ofReal_one]
    rw [show (volume : Measure ℝ) univ = ⊤ from top_unique <|
      le_of_tendsto' ENNReal.tendsto_ofReal_atTop fun R ↦ by
        have hm := measure_mono (μ := (volume : Measure ℝ)) (subset_univ (Ico (0 : ℝ) R))
        rwa [Real.volume_Ico, sub_zero] at hm]; exact le_top
  let 𝒟 := standardDyadicLattice 2 le_rfl
  have hI60 : 𝒟.interval 6 0 = Ico (0 : ℝ) 64 := by
    simp [𝒟, DyadicLattice.interval_def, DyadicLattice.left_def, DyadicLattice.right_def,
      DyadicLattice.len_def]; norm_num
  have hroot : IsFiniteRootedSubtree 𝒟 (Ico 0 64) {Ico 0 64} :=
    ⟨Finset.mem_singleton_self _, fun I hI ↦ by
      rw [Finset.mem_singleton.mp hI]; exact ⟨hI60 ▸ 𝒟.interval_mem_intervals 6 0, Subset.rfl⟩,
      fun I hI _ _ hIQ hQJ ↦ by
        rw [Finset.mem_singleton.mp hI] at hIQ
        exact Finset.mem_singleton.mpr (Subset.antisymm hQJ hIQ)⟩
  have hspread : HasScaleSpread 2 0 {Ico (0 : ℝ) 64} := fun I hI J hJ ↦ by
    rw [Finset.mem_singleton.mp hI, Finset.mem_singleton.mp hJ, pow_zero, one_mul]
  obtain ⟨g₁, g₂, g₃, g₄, hg_meas, _, _, hform_ne⟩ :=
    exists_admissibleTrilinearForm_ne_zero (isAdmissibleTrilinearKernel_iff.mp hK).1.continuous hp₀
  let hval : ℝ := |admissibleTrilinearForm K g₁ g₂ g₃ g₄|
  have hhval_pos : 0 < hval := abs_pos.mpr hform_ne
  let M : ℝ := (C + ε + 1) / hval; have hM_pos : 0 < M := div_pos (by linarith) hhval_pos
  have havg0 : ∀ (f : ℝ → ℝ) (I : Set ℝ), intervalLpAvg 0 f I ≤ 1 := fun _ _ ↦ by
    simp [intervalLpAvg_def]
  have hloc := hC 0 1 zero_le_one hglob1 𝒟 (Ico 0 64) {Ico 0 64} hroot hspread
    (fun _ ↦ K) (fun I hI ↦ by rw [Finset.mem_singleton.mp hI]; exact hK)
    (M • g₁) g₂ g₃ g₄ ⟨hg_meas.1.const_smul M, hg_meas.2⟩
    (fun I _ ↦ ⟨havg0 _ I, havg0 _ I, havg0 _ I, havg0 _ I⟩)
  have hsmul : admissibleTrilinearForm K (M • g₁) g₂ g₃ g₄ =
      M * admissibleTrilinearForm K g₁ g₂ g₃ g₄ := by
    simpa using admissibleTrilinearForm_const_smul K M 1 1 1 g₁ g₂ g₃ g₄
  simp only [Finset.sum_singleton, hsmul, Real.eNorm_eq_ofReal_abs, abs_mul, Real.volume_Ico,
    sub_zero, ENNReal.ofReal_one, mul_one] at hloc; rw [abs_of_pos hM_pos] at hloc
  have hlhs : ENNReal.ofReal 64 * ENNReal.ofReal (M * |admissibleTrilinearForm K g₁ g₂ g₃ g₄|) =
      ENNReal.ofReal (64 * (C + ε + 1)) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; change 64 * (M * hval) = _
    dsimp [M]; field_simp [hhval_pos.ne']
  have hrhs : (ENNReal.ofReal C + ENNReal.ofReal ε) * ENNReal.ofReal 64 =
      ENNReal.ofReal (64 * (C + ε)) := by
    rw [← ENNReal.ofReal_add hC_pos.le hε_pos.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [hlhs, hrhs] at hloc
  exact not_lt_of_ge hloc ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))

end Witnesses

end MeasureTheory
