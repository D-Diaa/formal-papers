module

public import PaperLib.Dynamics.EscapeRate.CyclicCoding

/-!
# Irreducible-to-Primitive Reduction for Symbolic Discrete Escape Rates

Building on `PaperLib.Dynamics.EscapeRate.CyclicCoding`, this module establishes the Frobenius
cyclic survival sandwich, nested-hole transfer along residue progressions `n * d + m` (`1 ≤ m ≤ d`),
and the reduction (under standard Lean axioms) from irreducible finite-alphabet one-sided Markov
shifts to primitive
ones:

1. **Two-sided cyclic-phase survival sandwich
   (`CyclicDecomposition.discreteEscapeRate_eq_one_div_mul_block`)**:
   - For any measurable hole `H ⊆ D.phaseSet 0` and any shift-invariant probability measure `μ`,
     the survival probabilities satisfy
     `ν (S^B_k) ≤ d * μ (S_{k * d})` and `μ (S_{(k + 1) * d}) ≤ ν (S^B_k)`, yielding exact
     rescaling `discreteEscapeRate μ σ H = (1 / d) * discreteEscapeRate ν σ_B (flatten⁻¹' H)`.
2. **Residue-progression nested-hole lifting (`CyclicDecomposition.exists_block_nestedHoleSeq`)**:
   - Every `IsNestedHoleSeq T μ I z` induces, for each `1 ≤ m ≤ d`, a nested hole sequence `J` on
     the primitive `(d + m)`-block shift agreeing eventually with `flatten⁻¹' I (n * d + m)`.
3. **Residue-progression escape-rate helpers (`discreteEscapeRate_div_eq_block`,
   `tendsto_atTop_of_residue_step`)**:
   - Relates the discrete escape-rate ratio along `n * d + m` to the corresponding block-shift
     ratio and packages residue-class limit assembly for `Formula.lean`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Dynamics

namespace CyclicDecomposition

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → ι → Prop} {a₀ : ι}

/-- Two-sided cyclic-phase survival sandwich: for every measurable hole `H ⊆ D.phaseSet 0` and any
`oneSidedMarkovShift T`-invariant probability measure `μ`, the `T`-escape rate through `H` equals
`(1 / d)` times the `D.TBlock m`-escape rate through `flatten ⁻¹' H`. -/
theorem discreteEscapeRate_eq_one_div_mul_block [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (D : CyclicDecomposition T a₀) {m : ℕ}
    (hm1 : 1 ≤ m) (hmd : m ≤ D.d)
    (z : OneSidedMarkovSpace T) (hz : z ∈ D.phaseSet 0)
    {μ : Measure (OneSidedMarkovSpace T)} [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving (oneSidedMarkovShift T) μ μ)
    {H : Set (OneSidedMarkovSpace T)} (hH : MeasurableSet H) (hH0 : H ⊆ D.phaseSet 0) :
    discreteEscapeRate μ (oneSidedMarkovShift T) H =
      ((1 / (D.d : ℝ) : ℝ) : EReal) *
        discreteEscapeRate (D.blockMeasure m z hz μ) (oneSidedMarkovShift (D.TBlock m))
          (D.flatten hm1 ⁻¹' H) := by
  set ν := D.blockMeasure m z hz μ
  set σ := oneSidedMarkovShift T
  set σB := oneSidedMarkovShift (D.TBlock m)
  set HB := D.flatten hm1 ⁻¹' H
  have hS0 (k : ℕ) : discreteSurvivalSet σ H (k * D.d) ∩ D.phaseSet 0 =
      D.flatten hm1 '' discreteSurvivalSet σB HB k := by
    ext x; simp only [mem_inter_iff, mem_discreteSurvivalSet_iff, mem_image]
    constructor
    · rintro ⟨hxS, hx0⟩
      refine ⟨D.unflatten m z hz x, fun j hj ↦ ?_, D.flatten_unflatten hm1 z hz hx0⟩
      change σB^[j] (D.unflatten m z hz x) ∉ D.flatten hm1 ⁻¹' H
      rw [mem_preimage, ← D.flatten_shift hm1 _ j, D.flatten_unflatten hm1 z hz hx0]
      exact hxS (j * D.d) (Nat.mul_lt_mul_of_pos_right hj D.hd_pos)
    · rintro ⟨y, hyS, rfl⟩
      refine ⟨fun i hi hmem ↦ ?_, D.flatten_mem_phaseSet_zero hm1 y⟩
      have hcl : D.cls ((σ^[i] (D.flatten hm1 y)).1 0) = 0 := (D.mem_phaseSet_iff 0 _).mp (hH0 hmem)
      rw [D.cls_shift_iterate, show D.cls ((D.flatten hm1 y).1 0) = 0 from
        D.flatten_mem_phaseSet_zero hm1 y, zero_add] at hcl
      obtain ⟨j, rfl⟩ := Nat.dvd_of_mod_eq_zero hcl
      rw [mul_comm] at hi hmem
      have hj : j < k := Nat.lt_of_mul_lt_mul_right hi
      rw [D.flatten_shift hm1 y j] at hmem
      exact hyS j hj hmem
  have hmeas_SB (k : ℕ) : MeasurableSet (discreteSurvivalSet σB HB k) :=
    (hH.preimage (D.measurable_flatten hm1)).discreteSurvivalSet
      (measurable_oneSidedMarkovShift _) k
  have hν_eq (k : ℕ) :
      ν (discreteSurvivalSet σB HB k) =
        (D.d : ℝ≥0∞) * μ (discreteSurvivalSet σ H (k * D.d) ∩ D.phaseSet 0) := by
    rw [hS0 k]; exact D.blockMeasure_apply hm1 hmd z hz μ (hmeas_SB k)
  have hμ_S0 (k : ℕ) :
      μ (discreteSurvivalSet σ H (k * D.d) ∩ D.phaseSet 0) =
        (D.d : ℝ≥0∞)⁻¹ * ν (discreteSurvivalSet σB HB k) := by
    rw [hν_eq k, ← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr D.hd_pos.ne')
      (ENNReal.natCast_ne_top _), one_mul]
  have hlo (k : ℕ) :
      ν (discreteSurvivalSet σB HB k) ≤ (D.d : ℝ≥0∞) * μ (discreteSurvivalSet σ H (k * D.d)) := by
    rw [hν_eq k]; exact mul_le_mul_right (measure_mono inter_subset_left) _
  have hhi (k : ℕ) :
      μ (discreteSurvivalSet σ H ((k + 1) * D.d)) ≤ ν (discreteSurvivalSet σB HB k) := by
    have hpart : discreteSurvivalSet σ H ((k + 1) * D.d) =
        ⋃ r ∈ Finset.range D.d, (discreteSurvivalSet σ H ((k + 1) * D.d) ∩ D.phaseSet r) := by
      ext x
      simp only [mem_iUnion, Finset.mem_range, mem_inter_iff, CyclicDecomposition.mem_phaseSet_iff]
      exact ⟨fun hx ↦ ⟨D.cls (x.1 0), D.cls_lt _, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
    have hdisj : (Finset.range D.d : Set ℕ).PairwiseDisjoint
        (fun r ↦ discreteSurvivalSet σ H ((k + 1) * D.d) ∩ D.phaseSet r) :=
      fun r₁ _ r₂ _ hne ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (hx₁.2.symm.trans hx₂.2)
    have hmeas_part (r : ℕ) :
        MeasurableSet (discreteSurvivalSet σ H ((k + 1) * D.d) ∩ D.phaseSet r) :=
      (hH.discreteSurvivalSet (measurable_oneSidedMarkovShift _) _).inter
        (D.measurableSet_phaseSet r)
    have hr_le (r : ℕ) (hr : r ∈ Finset.range D.d) :
        μ (discreteSurvivalSet σ H ((k + 1) * D.d) ∩ D.phaseSet r) ≤
          (D.d : ℝ≥0∞)⁻¹ * ν (discreteSurvivalSet σB HB k) := by
      have hr_lt : r < D.d := Finset.mem_range.mp hr
      let tr : ℕ := (D.d - r) % D.d
      have hsub_r : discreteSurvivalSet σ H ((k + 1) * D.d) ∩ D.phaseSet r ⊆
          σ^[tr] ⁻¹' (discreteSurvivalSet σ H (k * D.d) ∩ D.phaseSet 0) := by
        rintro x ⟨hxS, hxr⟩
        refine ⟨fun i hi ↦ ?_, ?_⟩
        · have htr_lt : tr < D.d := Nat.mod_lt _ D.hd_pos
          rw [← Function.iterate_add_apply]
          exact hxS (i + tr) (by rw [Nat.succ_mul]; omega)
        · change D.cls ((σ^[tr] x).1 0) = 0
          rw [D.cls_shift_iterate, show D.cls (x.1 0) = r from hxr]
          dsimp [tr]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show r + (D.d - r) = D.d by omega, Nat.mod_self]
      have hmeas_S0 : MeasurableSet (discreteSurvivalSet σ H (k * D.d) ∩ D.phaseSet 0) :=
        (hH.discreteSurvivalSet (measurable_oneSidedMarkovShift _) _).inter
          (D.measurableSet_phaseSet 0)
      calc μ (discreteSurvivalSet σ H ((k + 1) * D.d) ∩ D.phaseSet r)
          ≤ μ (σ^[tr] ⁻¹' (discreteSurvivalSet σ H (k * D.d) ∩ D.phaseSet 0)) := measure_mono hsub_r
        _ = μ (discreteSurvivalSet σ H (k * D.d) ∩ D.phaseSet 0) :=
            (hmp.iterate tr).measure_preimage hmeas_S0.nullMeasurableSet
        _ = (D.d : ℝ≥0∞)⁻¹ * ν (discreteSurvivalSet σB HB k) := hμ_S0 k
    rw [hpart, measure_biUnion_finset hdisj (fun r _ ↦ hmeas_part r)]
    calc ∑ r ∈ Finset.range D.d, μ (discreteSurvivalSet σ H ((k + 1) * D.d) ∩ D.phaseSet r)
        ≤ ∑ _ ∈ Finset.range D.d, ((D.d : ℝ≥0∞)⁻¹ * ν (discreteSurvivalSet σB HB k)) :=
          Finset.sum_le_sum hr_le
      _ = ν (discreteSurvivalSet σB HB k) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr D.hd_pos.ne') (ENNReal.natCast_ne_top _),
            one_mul]
  rw [discreteEscapeRate_eq_one_div_mul_of_step D.hd_pos, discreteEscapeRate_def]
  congr 1; rw [neg_inj]
  have hlog_d : ENNReal.log (D.d : ℝ≥0∞) = (Real.log (D.d : ℝ) : EReal) := by
    rw [ENNReal.log_pos_real (Nat.cast_ne_zero.mpr D.hd_pos.ne') (ENNReal.natCast_ne_top _),
      ENNReal.toReal_natCast]
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    have hprob_ν : IsProbabilityMeasure ν := D.isProbabilityMeasure_blockMeasure hm1 hmd z hz hmp
    rcases le_or_gt (0 : EReal) b with hb0 | hbneg
    · refine (limsup_le_of_le (by isBoundedDefault) ?_).trans hb0
      filter_upwards with k
      exact mul_nonpos_of_nonneg_of_nonpos
        (EReal.coe_nonneg.2 (one_div_nonneg.2 (Nat.cast_nonneg k))) discreteLogSurvival_nonpos
    · lift b to ℝ using ⟨ne_top_of_lt hbneg, ne_bot_of_gt hb⟩
      obtain ⟨b', hlt1, hlt2⟩ := exists_between hb
      lift b' to ℝ using ⟨ne_top_of_lt (hlt2.trans (EReal.coe_lt_top b)), ne_bot_of_gt hlt1⟩
      obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hlt1)
      obtain ⟨K₁, hK₁⟩ := exists_nat_gt (-b / (b - b'))
      refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [eventually_ge_atTop (max (K₀ + 1) (max (K₁ + 1) 2))] with k hk
      have hk1 : K₀ ≤ k - 1 := by omega
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
      have hk1_pos : (0 : ℝ) < (k - 1 : ℕ) := Nat.cast_pos.2 (by omega)
      have hstep_le :
          discreteLogSurvival μ σ H (k * D.d) ≤ discreteLogSurvival ν σB HB (k - 1) := by
        rw [show k = (k - 1) + 1 by omega]
        exact ENNReal.log_monotone (hhi (k - 1))
      have hrat : (((k - 1 : ℕ) : ℝ) / (k : ℝ)) * b' ≤ b := by
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        rw [div_mul_eq_mul_div, div_le_iff₀ hk_pos, hcast]
        have hK1_lt : -b / (b - b') < (k : ℝ) - 1 := by
          rw [← hcast]; exact hK₁.trans_le (Nat.cast_le.2 (by omega))
        have := (div_lt_iff₀ (sub_pos.2 (EReal.coe_lt_coe_iff.1 hlt2))).1 hK1_lt
        linarith
      calc ((1 / (k : ℝ) : ℝ) : EReal) * discreteLogSurvival μ σ H (k * D.d)
          ≤ ((1 / (k : ℝ) : ℝ) : EReal) * discreteLogSurvival ν σB HB (k - 1) :=
            mul_le_mul_of_nonneg_left hstep_le (EReal.coe_nonneg.2 (one_div_nonneg.2 hk_pos.le))
        _ = ((((k - 1 : ℕ) : ℝ) / (k : ℝ) : ℝ) : EReal) *
              (((1 / ((k - 1 : ℕ) : ℝ) : ℝ) : EReal) * discreteLogSurvival ν σB HB (k - 1)) := by
            rw [← mul_assoc, ← EReal.coe_mul]
            congr 1; exact EReal.coe_eq_coe_iff.2 (by field_simp [hk_pos.ne', hk1_pos.ne'])
        _ ≤ ((((k - 1 : ℕ) : ℝ) / (k : ℝ) : ℝ) : EReal) * (b' : EReal) :=
            mul_le_mul_of_nonneg_left (hK₀ (k - 1) hk1).le
              (EReal.coe_nonneg.2 (div_nonneg hk1_pos.le hk_pos.le))
        _ = (((((k - 1 : ℕ) : ℝ) / (k : ℝ)) * b' : ℝ) : EReal) := (EReal.coe_mul _ _).symm
        _ ≤ (b : EReal) := EReal.coe_le_coe_iff.2 hrat
  · set c : ℝ := Real.log (D.d : ℝ)
    have hle_ev :
        (fun k : ℕ ↦ ((1 / (k : ℝ) : ℝ) : EReal) * discreteLogSurvival ν σB HB k) ≤ᶠ[atTop]
          fun k : ℕ ↦ ((1 / (k : ℝ) : ℝ) : EReal) * discreteLogSurvival μ σ H (k * D.d) +
            ((c / (k : ℝ) : ℝ) : EReal) := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
      have h1 : discreteLogSurvival ν σB HB k ≤
          discreteLogSurvival μ σ H (k * D.d) + (c : EReal) := by
        have hlog_lo := ENNReal.log_monotone (hlo k)
        rw [ENNReal.log_mul_add, hlog_d, add_comm (c : EReal)] at hlog_lo
        exact hlog_lo
      calc ((1 / (k : ℝ) : ℝ) : EReal) * discreteLogSurvival ν σB HB k
          ≤ ((1 / (k : ℝ) : ℝ) : EReal) * (discreteLogSurvival μ σ H (k * D.d) + (c : EReal)) :=
            mul_le_mul_of_nonneg_left h1 (EReal.coe_nonneg.2 (one_div_nonneg.2 hk_pos.le))
        _ = ((1 / (k : ℝ) : ℝ) : EReal) * discreteLogSurvival μ σ H (k * D.d) +
              ((c / (k : ℝ) : ℝ) : EReal) := by
            cases discreteLogSurvival μ σ H (k * D.d) with
            | bot =>
              rw [EReal.bot_add, EReal.coe_mul_bot_of_pos (one_div_pos.2 hk_pos), EReal.bot_add]
            | top =>
              rw [EReal.top_add_coe, EReal.coe_mul_top_of_pos (one_div_pos.2 hk_pos),
                EReal.top_add_coe]
            | coe r =>
              rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
              exact EReal.coe_eq_coe_iff.2 (by field_simp [hk_pos.ne'])
    have hv : limsup (fun k : ℕ ↦ ((c / (k : ℝ) : ℝ) : EReal)) atTop = 0 :=
      (show Tendsto (fun k : ℕ ↦ ((c / (k : ℝ) : ℝ) : EReal)) atTop (𝓝 (0 : EReal)) by
        simpa [EReal.coe_zero] using EReal.tendsto_coe.2
          ((tendsto_const_nhds (x := c)).div_atTop tendsto_natCast_atTop_atTop)).limsup_eq
    calc limsup (fun k : ℕ ↦ ((1 / (k : ℝ) : ℝ) : EReal) * discreteLogSurvival ν σB HB k) atTop
        ≤ limsup (fun k : ℕ ↦ ((1 / (k : ℝ) : ℝ) : EReal) * discreteLogSurvival μ σ H (k * D.d) +
            ((c / (k : ℝ) : ℝ) : EReal)) atTop :=
          limsup_le_limsup hle_ev (by isBoundedDefault) (by isBoundedDefault)
      _ ≤ limsup (fun k : ℕ ↦ ((1 / (k : ℝ) : ℝ) : EReal) *
            discreteLogSurvival μ σ H (k * D.d)) atTop +
            limsup (fun k : ℕ ↦ ((c / (k : ℝ) : ℝ) : EReal)) atTop :=
          EReal.limsup_add_le (Or.inr (by rw [hv]; exact EReal.zero_ne_top))
            (Or.inr (by rw [hv]; exact EReal.zero_ne_bot))
      _ = limsup (fun k : ℕ ↦ ((1 / (k : ℝ) : ℝ) : EReal) *
            discreteLogSurvival μ σ H (k * D.d)) atTop := by rw [hv, add_zero]

private lemma cylinder_eq_biUnion_of_le {A : Type*} [Finite A] (R : A → A → Prop)
    {k n : ℕ} (hkn : k ≤ n) (w : Fin k → A) :
    ∃ S : Finset (Fin n → A), oneSidedCylinder R w = ⋃ W ∈ S, oneSidedCylinder R W := by
  classical
  cases nonempty_fintype A
  refine ⟨Finset.univ.filter fun W : Fin n → A ↦
    ∀ j : Fin k, W ⟨j.1, lt_of_lt_of_le j.2 hkn⟩ = w j, ?_⟩
  ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_oneSidedCylinder_iff,
    mem_iUnion, exists_prop]
  exact ⟨fun hy ↦ ⟨fun j ↦ y.1 j.1, fun j ↦ hy j, fun _ ↦ rfl⟩,
    fun ⟨W, hW, hyW⟩ j ↦ (hyW ⟨j.1, lt_of_lt_of_le j.2 hkn⟩).trans (hW j)⟩

/-- Lift a nested hole sequence `I` around `z ∈ D.phaseSet 0` to a nested hole sequence `J` on the
overlapping `(D.d + m)`-block shift agreeing with `D.flatten hm1 ⁻¹' I (n * D.d + m)` for all
`n ≥ N₁`. -/
lemma exists_block_nestedHoleSeq [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (D : CyclicDecomposition T a₀) {m : ℕ} (hm1 : 1 ≤ m) (hmd : m ≤ D.d)
    {z : OneSidedMarkovSpace T} (hz : z ∈ D.phaseSet 0)
    {ψ : OneSidedMarkovSpace T → ℝ} {P : ℝ} {μ : Measure (OneSidedMarkovSpace T)}
    (hμ : IsOneSidedGibbsMeasure T ψ P μ)
    {I : ℕ → Set (OneSidedMarkovSpace T)} (hI : IsNestedHoleSeq T μ I z) :
    ∃ (N₁ : ℕ) (J : ℕ → Set (OneSidedMarkovSpace (D.TBlock m))),
      IsNestedHoleSeq (D.TBlock m) (D.blockMeasure m z hz μ) J (D.unflatten m z hz z) ∧
        ∀ n ≥ N₁, J n = D.flatten hm1 ⁻¹' I (n * D.d + m) := by
  set zB := D.unflatten m z hz z
  have hfz : D.flatten hm1 zB = z := D.flatten_unflatten hm1 z hz hz
  obtain ⟨c, hc_pos, ρI, hρI0, hρI1, hI_dec⟩ := hI.2.2.2.1
  obtain ⟨l, κ, hκ_pos, hl_rat, hl_sub⟩ := hI.2.2.2.2.1
  obtain ⟨N₀, hN₀_lin⟩ := exists_nat_gt ((2 * ((D.d : ℝ) + (m : ℝ))) / (κ * (D.d : ℝ)))
  have hper_ev : ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 0 < q →
      Function.minimalPeriod (oneSidedMarkovShift (D.TBlock m)) zB = q →
        (oneSidedMarkovShift T)^[q * D.d] ⁻¹' I (n * D.d + m) ∩
          oneSidedCylinder T (fun j : Fin (q * D.d) ↦ z.1 j.1) ⊆ I (n * D.d + m) := by
    by_cases hzB_per : zB ∈ Function.periodicPts (oneSidedMarkovShift (D.TBlock m))
    · set q₀ := Function.minimalPeriod (oneSidedMarkovShift (D.TBlock m)) zB
      have hq₀_pos : 0 < q₀ := Function.minimalPeriod_pos_of_mem_periodicPts hzB_per
      have hp_eq := (D.minimalPeriod_and_escapeRateFactor_block hm1 hmd z hz ψ P).1
      have hev := hI.2.2.2.2.2 (q₀ * D.d) (Nat.mul_pos hq₀_pos D.hd_pos) hp_eq
      obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev
      filter_upwards [eventually_ge_atTop M₀] with n hn q _ hq
      subst hq
      exact hM₀ (n * D.d + m) (by
        have : n ≤ n * D.d := Nat.le_mul_of_pos_right n D.hd_pos; omega)
    · refine Eventually.of_forall fun _ q hq_pos hmin ↦ ?_
      exfalso; exact hzB_per (Function.minimalPeriod_pos_iff_mem_periodicPts.mp (hmin ▸ hq_pos))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hper_ev
  let N₁ : ℕ := max (max N₀ N₂) 2
  have hL_ge_one (n : ℕ) (hn : N₁ ≤ n) : D.d + m ≤ l (n * D.d + m) := by
    have hN₀_lt : (2 * ((D.d : ℝ) + (m : ℝ))) / (κ * (D.d : ℝ)) < (n : ℝ) :=
      hN₀_lin.trans_le (Nat.cast_le.mpr (((le_max_left _ _).trans (le_max_left _ _)).trans hn))
    have hd_pos_r : (0 : ℝ) < D.d := Nat.cast_pos.mpr D.hd_pos
    have hmul : 2 * ((D.d : ℝ) + (m : ℝ)) < (n : ℝ) * (κ * (D.d : ℝ)) :=
      (div_lt_iff₀ (mul_pos hκ_pos hd_pos_r)).mp hN₀_lt
    have h1 : κ < (l (n * D.d + m) : ℝ) / ((n * D.d + m : ℕ) : ℝ) :=
      (hl_rat (n * D.d + m) (by omega)).1
    have hpos_ndm : (0 : ℝ) < ((n * D.d + m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : κ * ((n * D.d + m : ℕ) : ℝ) < (l (n * D.d + m) : ℝ) := (lt_div_iff₀ hpos_ndm).mp h1
    have h3 : (D.d : ℝ) + (m : ℝ) < (l (n * D.d + m) : ℝ) := by
      push_cast at h2
      have : (0 : ℝ) ≤ κ * (m : ℝ) := mul_nonneg hκ_pos.le (Nat.cast_nonneg m)
      have : (0 : ℝ) ≤ (D.d : ℝ) + (m : ℝ) := by positivity
      linarith
    exact_mod_cast h3.le
  let J : ℕ → Set (OneSidedMarkovSpace (D.TBlock m)) := fun n ↦
    if n = 0 then univ
    else if n < N₁ then oneSidedCylinder (D.TBlock m) (fun j : Fin 1 ↦ zB.1 j.1)
    else D.flatten hm1 ⁻¹' I (n * D.d + m)
  refine ⟨N₁, J, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun n hn ↦ by
    dsimp only [J]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]⟩
  · intro n; dsimp only [J]
    by_cases hn0 : n = 0
    · subst hn0; rw [ite_eq_left rfl]
      exact ⟨{Fin.elim0}, by ext y; simp [oneSidedCylinder_def]⟩
    · rw [ite_eq_right hn0]
      split_ifs
      · exact cylinder_eq_biUnion_of_le (D.TBlock m) (Nat.pos_of_ne_zero hn0) _
      · obtain ⟨S, hS⟩ := hI.1 (n * D.d + m)
        classical
        choose F hF using fun w : Fin (n * D.d + m) → ι ↦
          D.preimage_flatten_cylinder hm1 hmd (by omega : 1 ≤ n) w
        refine ⟨S.biUnion F, ?_⟩
        rw [hS, preimage_iUnion₂, Finset.set_biUnion_biUnion]
        exact iUnion₂_congr fun w _ ↦ hF w
  · intro n; dsimp only [J]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · rw [ite_eq_right (Nat.succ_ne_zero n), ite_eq_right hn0]
      by_cases h1 : n + 1 < N₁
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1]
        by_cases h2 : n < N₁
        · rw [ite_eq_left h2]
          intro y hy j
          fin_cases j
          have hsub : I ((n + 1) * D.d + m) ⊆
              oneSidedCylinder T (fun k : Fin (D.d + m) ↦ z.1 k.1) := fun x hx k ↦
            hl_sub _ hx ⟨k.1, lt_of_lt_of_le k.2 (hL_ge_one (n + 1) (by omega))⟩
          have hy' := hsub hy
          ext k
          have hcoord : (D.flatten hm1 y).1 (0 * D.d + k.1) =
              (D.flatten hm1 zB).1 (0 * D.d + k.1) := by
            simpa [hfz] using hy' k
          exact (D.flatten_block_coord hm1 hmd y 0 k).trans
            (hcoord.trans (D.flatten_block_coord hm1 hmd zB 0 k).symm)
        · rw [ite_eq_right h2]
          exact preimage_mono (hI.antitone (by
            have : n * D.d ≤ (n + 1) * D.d := Nat.mul_le_mul_right D.d (Nat.le_succ n); omega))
  · ext y; simp only [mem_iInter, mem_singleton_iff]
    refine ⟨fun hy ↦ ?_, fun hy n ↦ ?_⟩
    · apply D.injective_flatten hm1 hmd
      rw [hfz, ← mem_singleton_iff, ← hI.2.2.1, mem_iInter]
      intro M
      have hmem : D.flatten hm1 y ∈ I ((M + N₁) * D.d + m) := by
        have := hy (M + N₁); dsimp only [J] at this
        rwa [ite_eq_right (by omega), ite_eq_right (by omega)] at this
      exact hI.antitone (by
        have : M + N₁ ≤ (M + N₁) * D.d := Nat.le_mul_of_pos_right _ D.hd_pos; omega) hmem
    · subst hy; dsimp only [J]; split_ifs
      · trivial
      · intro _; rfl
      · change D.flatten hm1 zB ∈ I (n * D.d + m); rw [hfz]; exact hI.mem _
  · have hprob_μ := hμ.1
    have hprob_ν : IsProbabilityMeasure (D.blockMeasure m z hz μ) :=
      D.isProbabilityMeasure_blockMeasure hm1 hmd z hz hμ.2.1
    let C' : ℝ := max ((D.d : ℝ) * c) (1 / ρI ^ N₁)
    refine ⟨C', lt_of_lt_of_le (div_pos one_pos (pow_pos hρI0 N₁)) (le_max_right _ _),
      ρI, hρI0, hρI1, fun n ↦ ?_⟩
    by_cases hn : n < N₁
    · have h1 : (D.blockMeasure m z hz μ).real (J n) ≤ 1 := by simp
      have hpow : ρI ^ N₁ ≤ ρI ^ n := pow_le_pow_of_le_one hρI0.le hρI1.le hn.le
      have h2 : 1 ≤ (1 / ρI ^ N₁) * ρI ^ n := by
        rw [one_div_mul_eq_div, one_le_div (pow_pos hρI0 N₁)]; exact hpow
      exact h1.trans
        (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρI0.le n)))
    · have hge : N₁ ≤ n := Nat.le_of_not_lt hn
      have hJ : J n = D.flatten hm1 ⁻¹' I (n * D.d + m) := by
        dsimp only [J]; rw [ite_eq_right (by omega), ite_eq_right hn]
      have hsub0 : I (n * D.d + m) ⊆ D.phaseSet 0 := fun x hx ↦ by
        have hx0 := hl_sub _ hx ⟨0, lt_of_lt_of_le (by omega) (hL_ge_one n hge)⟩
        change D.cls (x.1 0) = 0; rw [hx0]; exact hz
      rw [hJ, (D.blockMeasure_preimage_flatten hm1 hmd z hz μ (hI.measurableSet _) hsub0).2]
      have hpow_le : ρI ^ (n * D.d + m) ≤ ρI ^ n :=
        pow_le_pow_of_le_one hρI0.le hρI1.le (by
          have : n ≤ n * D.d := Nat.le_mul_of_pos_right n D.hd_pos; omega)
      calc (D.d : ℝ) * μ.real (I (n * D.d + m))
          ≤ (D.d : ℝ) * (c * ρI ^ (n * D.d + m)) :=
            mul_le_mul_of_nonneg_left (hI_dec _) (Nat.cast_nonneg D.d)
        _ = ((D.d : ℝ) * c) * ρI ^ (n * D.d + m) := (mul_assoc _ _ _).symm
        _ ≤ ((D.d : ℝ) * c) * ρI ^ n :=
            mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (Nat.cast_nonneg D.d) hc_pos.le)
        _ ≤ C' * ρI ^ n := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hρI0.le n)
  · let L : ℕ → ℕ := fun n ↦
      if n = 0 then 0
      else if n < N₁ then 1
      else min n ((l (n * D.d + m) - m) / D.d)
    let κ' : ℝ := min (κ / 2) (1 / (2 * (N₁ : ℝ)))
    have hκ'_pos : 0 < κ' := lt_min (half_pos hκ_pos) (by positivity)
    refine ⟨L, κ', hκ'_pos, fun n hn1 ↦ ?_, fun n ↦ ?_⟩
    · dsimp only [L]; rw [ite_eq_right (by omega)]
      by_cases hlt : n < N₁
      · rw [ite_eq_left hlt]
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
        refine ⟨?_, div_le_one_of_le₀ (by exact_mod_cast hn1) hn_pos.le⟩
        calc κ' ≤ 1 / (2 * (N₁ : ℝ)) := min_le_right _ _
          _ < 1 / (n : ℝ) := by
              refine one_div_lt_one_div_of_lt hn_pos ?_
              have : (n : ℝ) < (N₁ : ℝ) := Nat.cast_lt.mpr hlt
              linarith
          _ = ((1 : ℕ) : ℝ) / (n : ℝ) := by simp
      · rw [ite_eq_right hlt]
        have hge : N₁ ≤ n := Nat.le_of_not_lt hlt
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
        refine ⟨?_, div_le_one_of_le₀ (by exact_mod_cast min_le_left _ _) hn_pos.le⟩
        rw [lt_div_iff₀ hn_pos]
        have h1 : κ' * (n : ℝ) ≤ (κ / 2) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hn_pos.le
        have h2 : (κ / 2) * (n : ℝ) < (n : ℝ) := by
          have hk1 : κ < 1 := (hl_rat 1 le_rfl).1.trans_le (hl_rat 1 le_rfl).2
          nlinarith
        set qv : ℕ := (l (n * D.d + m) - m) / D.d
        have hdiv_mod := Nat.div_add_mod' (l (n * D.d + m) - m) D.d
        change qv * D.d + (l (n * D.d + m) - m) % D.d = l (n * D.d + m) - m at hdiv_mod
        have hmod_lt : (l (n * D.d + m) - m) % D.d < D.d := Nat.mod_lt _ D.hd_pos
        have hl_ge_m : m ≤ l (n * D.d + m) := by have := hL_ge_one n hge; omega
        have hl_le : (l (n * D.d + m) : ℝ) < ((qv : ℝ) + 1) * (D.d : ℝ) + (m : ℝ) := by
          have : l (n * D.d + m) < (qv + 1) * D.d + m := by rw [add_mul, one_mul]; omega
          exact_mod_cast this
        have hrat_lo : κ * ((n * D.d + m : ℕ) : ℝ) < (l (n * D.d + m) : ℝ) :=
          (lt_div_iff₀ (Nat.cast_pos.mpr (by omega))).mp (hl_rat (n * D.d + m) (by omega)).1
        have hN₀_lt : (2 * ((D.d : ℝ) + (m : ℝ))) / (κ * (D.d : ℝ)) < (n : ℝ) :=
          hN₀_lin.trans_le (Nat.cast_le.mpr (((le_max_left _ _).trans (le_max_left _ _)).trans hge))
        have hd_pos_r : (0 : ℝ) < D.d := Nat.cast_pos.mpr D.hd_pos
        have hmul_N : 2 * ((D.d : ℝ) + (m : ℝ)) < (n : ℝ) * (κ * (D.d : ℝ)) :=
          (div_lt_iff₀ (mul_pos hκ_pos hd_pos_r)).mp hN₀_lt
        have hqv_gt : (κ / 2) * (n : ℝ) < (qv : ℝ) := by
          push_cast at hrat_lo
          have hkm : 0 ≤ κ * (m : ℝ) := mul_nonneg hκ_pos.le (Nat.cast_nonneg m)
          have hdm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
          nlinarith
        have hmin_gt : (κ / 2) * (n : ℝ) < ((min n qv : ℕ) : ℝ) := by
          rw [Nat.cast_min]; exact lt_min h2 hqv_gt
        exact h1.trans_lt hmin_gt
    · by_cases hn0 : n = 0
      · subst hn0; intro _ _; simp [L, oneSidedCylinder_def]
      · by_cases hlt : n < N₁
        · have hJ : J n = oneSidedCylinder (D.TBlock m) (fun j : Fin 1 ↦ zB.1 j.1) := by
            dsimp only [J]; rw [ite_eq_right hn0, ite_eq_left hlt]
          have hL : L n = 1 := by dsimp only [L]; rw [ite_eq_right hn0, ite_eq_left hlt]
          rw [hJ, hL]
        · have hge : N₁ ≤ n := Nat.le_of_not_lt hlt
          have hJ : J n = D.flatten hm1 ⁻¹' I (n * D.d + m) := by
            dsimp only [J]; rw [ite_eq_right hn0, ite_eq_right hlt]
          have hL : L n = min n ((l (n * D.d + m) - m) / D.d) := by
            dsimp only [L]; rw [ite_eq_right hn0, ite_eq_right hlt]
          rw [hJ]
          intro y hy q
          have hqx := hl_sub (n * D.d + m) hy
          ext j
          have hlt_l : q.1 * D.d + j.1 < l (n * D.d + m) := by
            have hq2 : q.1 < min n ((l (n * D.d + m) - m) / D.d) := hL ▸ q.2
            have hq_lt : q.1 < (l (n * D.d + m) - m) / D.d :=
              lt_of_lt_of_le hq2 (min_le_right _ _)
            have hmul : (q.1 + 1) * D.d ≤ l (n * D.d + m) - m :=
              (Nat.le_div_iff_mul_le D.hd_pos).mp hq_lt
            have hl_ge_m : m ≤ l (n * D.d + m) := by have := hL_ge_one n hge; omega
            rw [Nat.succ_mul] at hmul; have := j.2; omega
          rw [D.flatten_block_coord hm1 hmd y q.1 j, D.flatten_block_coord hm1 hmd zB q.1 j, hfz]
          exact hqx ⟨q.1 * D.d + j.1, hlt_l⟩
  · intro q hq_pos hmin
    filter_upwards [eventually_ge_atTop N₁] with n hn
    have hJn : J n = D.flatten hm1 ⁻¹' I (n * D.d + m) := by
      dsimp only [J]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hJn]
    rintro y ⟨hy1, hy2⟩
    change D.flatten hm1 y ∈ I (n * D.d + m)
    refine hN₂ n (((le_max_right _ _).trans (le_max_left _ _)).trans hn) q hq_pos hmin ⟨?_, ?_⟩
    · change (oneSidedMarkovShift T)^[q * D.d] (D.flatten hm1 y) ∈ I (n * D.d + m)
      rw [D.flatten_shift hm1 y q]; exact hy1
    · intro k
      have hqk : k.1 / D.d < q := Nat.div_lt_of_lt_mul (mul_comm q D.d ▸ k.2)
      change (D.flatten hm1 y).1 k.1 = z.1 k.1
      rw [D.flatten_val_apply, hy2 ⟨k.1 / D.d, hqk⟩, ← hfz]; rfl

/-- Exact equality of normalized discrete escape-rate ratios along the residue progression
`n * D.d + m` (`1 ≤ m ≤ D.d`) between `T` and the overlapping block shift `D.TBlock m`. -/
lemma discreteEscapeRate_div_eq_block [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (D : CyclicDecomposition T a₀) {m : ℕ} (hm1 : 1 ≤ m) (hmd : m ≤ D.d)
    (z : OneSidedMarkovSpace T) (hz : z ∈ D.phaseSet 0)
    {ψ : OneSidedMarkovSpace T → ℝ} {P : ℝ} {μ : Measure (OneSidedMarkovSpace T)}
    (hμ : IsOneSidedGibbsMeasure T ψ P μ)
    {I : ℕ → Set (OneSidedMarkovSpace T)} (hI : IsNestedHoleSeq T μ I z) :
    ∀ᶠ n : ℕ in atTop,
      discreteEscapeRate μ (oneSidedMarkovShift T) (I (n * D.d + m)) /
          (μ.real (I (n * D.d + m)) : EReal) =
        discreteEscapeRate (D.blockMeasure m z hz μ) (oneSidedMarkovShift (D.TBlock m))
            (D.flatten hm1 ⁻¹' I (n * D.d + m)) /
          ((D.blockMeasure m z hz μ).real (D.flatten hm1 ⁻¹' I (n * D.d + m)) : EReal) := by
  obtain ⟨l, κ, hκ_pos, hl_rat, hl_sub⟩ := hI.2.2.2.2.1
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hl_pos : 1 ≤ l (n * D.d + m) := by
    have h1 := (hl_rat (n * D.d + m) (by omega)).1
    have hpos : 0 < (l (n * D.d + m) : ℝ) :=
      mul_pos hκ_pos (Nat.cast_pos.mpr (by omega)) |>.trans
        ((lt_div_iff₀ (Nat.cast_pos.mpr (by omega))).mp h1)
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp hpos)
  have hsub0 : I (n * D.d + m) ⊆ D.phaseSet 0 := fun x hx ↦ by
    have hx0 := hl_sub _ hx ⟨0, hl_pos⟩
    exact (D.mem_phaseSet_iff 0 x).mpr (hx0.symm ▸ hz)
  have hprob_μ : IsProbabilityMeasure μ := hμ.1
  have hrate := D.discreteEscapeRate_eq_one_div_mul_block hm1 hmd z hz hμ.2.1
    (hI.measurableSet _) hsub0
  have hmeas_eq := (D.blockMeasure_preimage_flatten hm1 hmd z hz μ (hI.measurableSet _) hsub0).2
  have hd_pos_r : (0 : ℝ) < D.d := Nat.cast_pos.mpr D.hd_pos
  have hμI_pos : 0 < μ.real (I (n * D.d + m)) :=
    hI.measureReal_pos_of_isOneSidedGibbsMeasure hμ _
  have hν_pos : 0 < (D.blockMeasure m z hz μ).real (D.flatten hm1 ⁻¹' I (n * D.d + m)) := by
    rw [hmeas_eq]; positivity
  rw [hrate, show μ.real (I (n * D.d + m)) =
      (1 / (D.d : ℝ)) * (D.blockMeasure m z hz μ).real (D.flatten hm1 ⁻¹' I (n * D.d + m)) by
    rw [hmeas_eq]; field_simp [hd_pos_r.ne']]
  set RB := discreteEscapeRate (D.blockMeasure m z hz μ) (oneSidedMarkovShift (D.TBlock m))
    (D.flatten hm1 ⁻¹' I (n * D.d + m))
  cases RB with
  | bot =>
    rw [EReal.bot_div_of_pos_ne_top (EReal.coe_pos.2 hν_pos) (EReal.coe_ne_top _),
      EReal.coe_mul_bot_of_pos (one_div_pos.2 hd_pos_r),
      EReal.bot_div_of_pos_ne_top
        (EReal.coe_pos.2 (mul_pos (one_div_pos.2 hd_pos_r) hν_pos)) (EReal.coe_ne_top _)]
  | top =>
    rw [EReal.top_div_of_pos_ne_top (EReal.coe_pos.2 hν_pos) (EReal.coe_ne_top _),
      EReal.coe_mul_top_of_pos (one_div_pos.2 hd_pos_r),
      EReal.top_div_of_pos_ne_top
        (EReal.coe_pos.2 (mul_pos (one_div_pos.2 hd_pos_r) hν_pos)) (EReal.coe_ne_top _)]
  | coe r =>
    rw [← EReal.coe_mul, ← EReal.coe_div, ← EReal.coe_div]
    exact EReal.coe_eq_coe_iff.2 (by field_simp [hd_pos_r.ne', hν_pos.ne'])

end CyclicDecomposition

/-- A sequence `u : ℕ → α` converges along `atTop` to `l` whenever every positive residue
progression `n ↦ u (n * d + (s + 1))` (`s : Fin d`) converges to `l`. -/
lemma tendsto_atTop_of_residue_step {α : Type*} {d : ℕ} (hd : 0 < d) {u : ℕ → α}
    {l : Filter α} (hprog : ∀ s : Fin d, Tendsto (fun n : ℕ ↦ u (n * d + (s.1 + 1))) atTop l) :
    Tendsto u atTop l := by
  classical
  rw [tendsto_iff_forall_eventually_mem]
  intro V hV
  have hev_all : ∀ s : Fin d, ∀ᶠ n : ℕ in atTop, u (n * d + (s.1 + 1)) ∈ V :=
    fun s ↦ (hprog s).eventually hV
  choose M hM using fun s : Fin d ↦ eventually_atTop.mp (hev_all s)
  let Mmax : ℕ := Finset.univ.sup M
  filter_upwards [eventually_ge_atTop (Mmax * d + 1)] with N hN
  let q : ℕ := (N - 1) / d
  let r : ℕ := (N - 1) % d
  have hr_lt : r < d := Nat.mod_lt _ hd
  have hN_eq : N = q * d + (r + 1) := by
    have := Nat.div_add_mod' (N - 1) d
    dsimp [q, r]; omega
  have hMle : M ⟨r, hr_lt⟩ ≤ Mmax := Finset.le_sup (Finset.mem_univ (⟨r, hr_lt⟩ : Fin d))
  have hq_ge : M ⟨r, hr_lt⟩ ≤ q :=
    hMle.trans ((Nat.le_div_iff_mul_le hd).mpr (by omega))
  rw [hN_eq]
  exact hM ⟨r, hr_lt⟩ q hq_ge

end Dynamics
