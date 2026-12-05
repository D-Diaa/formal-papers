module

public import PaperLib.Probability.ExtremeValue.Compactness.Criteria

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Probability.Distributions.GeneralizedExtremeValue.Max

/-!
# Discrete-Lattice Obstructions to Stochastic Compactness and Atomless Partial Limits

De Haan and Resnick's (1984) Corollary 4 rapid-decay obstruction for integer-supported laws
(`not_isStochasticallyCompact_of_tendsto_survivalFun_int_div`,
`not_isStochasticallyCompact_of_tendsto_survivalFun_nat_div`), convergence-of-types and
discrete-lattice atomlessness/Gumbel obstructions for partial limits
(`existsUnique_tendsto_ratio_of_isPartialLimitDistAlong`,
`not_nullSingletonClass_of_isPartialLimitDistAlong_int`,
`ne_gumbelMeasure_of_isPartialLimitDistAlong_int`,
`not_nullSingletonClass_of_isPartialLimitDistAlong_of_bdd`), and canonical exponential and
inverse-factorial benchmark witnesses (`isStochasticallyCompact_expMeasure`, `invFactorialLaw`,
`not_isStochasticallyCompact_invFactorialLaw`).

## Main declarations

* `ProbabilityTheory.cdf_eq_cdf_floor_of_measure_compl_int_eq_zero`,
  `ProbabilityTheory.survivalFun_eq_survivalFun_floor_of_measure_compl_int_eq_zero`:
  step-function identities for `ℤ`-supported laws.
* `ProbabilityTheory.not_isStochasticallyCompact_of_tendsto_survivalFun_int_div`,
  `ProbabilityTheory.not_isStochasticallyCompact_of_tendsto_survivalFun_nat_div`:
  de Haan–Resnick Corollary 4 rapid-decay obstructions.
* `ProbabilityTheory.existsUnique_tendsto_ratio_of_isPartialLimitDistAlong`,
  `ProbabilityTheory.samePosAffineType_of_isPartialLimitDistAlong`,
  `ProbabilityTheory.not_nullSingletonClass_of_isPartialLimitDistAlong_int`,
  `ProbabilityTheory.ne_gumbelMeasure_of_isPartialLimitDistAlong_int`,
  `ProbabilityTheory.not_nullSingletonClass_of_isPartialLimitDistAlong_of_bdd`,
  `ProbabilityTheory.ne_gumbelMeasure_of_isPartialLimitDistAlong_of_bdd`,
  `ProbabilityTheory.not_nullSingletonClass_of_isPartialLimitDist_int`,
  `ProbabilityTheory.ne_gumbelMeasure_of_isPartialLimitDist_int`:
  shared-subsequence convergence of types and lattice non-atomlessness / Gumbel obstructions.
* `ProbabilityTheory.isStochasticallyCompact_expMeasure`, `ProbabilityTheory.invFactorialLaw`,
  `ProbabilityTheory.not_isStochasticallyCompact_invFactorialLaw`,
  `ProbabilityTheory.not_inMaxDomainOfAttraction_invFactorialLaw`:
  positive exponential witness and negative inverse-factorial witness.
-/

public section

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

private lemma exists_continuousAt_cdf_mem_Ioo_of_isNonDegenerateLaw {ν : Measure ℝ}
    [hν : IsNonDegenerateLaw ν] :
    ∃ x : ℝ, ContinuousAt (cdf ν) x ∧ 0 < cdf ν x ∧ cdf ν x < 1 := by
  let _ : IsProbabilityMeasure ν := hν.toIsProbabilityMeasure
  obtain ⟨x₀, hx₀0, hx₀1⟩ := (isNonDegenerateLaw_iff_exists_cdf_mem_Ioo (μ := ν)).mp hν
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    (((cdf ν).right_continuous x₀).eventually (Iio_mem_nhds hx₀1))
  have hdense : Dense {x : ℝ | ContinuousAt (cdf ν) x} := by
    have hcount : ({x : ℝ | ¬ ContinuousAt (cdf ν) x}).Countable :=
      (cdf ν).mono.countable_not_continuousAt
    simpa [compl_ofPred] using hcount.dense_compl ℝ
  obtain ⟨x, ⟨hx_lo, _⟩, hcont⟩ := hdense.inter_open_nonempty (Ioo x₀ (x₀ + δ)) isOpen_Ioo
    (nonempty_Ioo.mpr (lt_add_of_pos_right x₀ hδ))
  refine ⟨x, hcont, hx₀0.trans_le (monotone_cdf ν hx_lo.le), hsub ⟨?_, hx_lo.le⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hx_lo)]; linarith

/-! ### 1. De Haan–Resnick (1984) Corollary 4: Discrete Rapid-Decay Obstruction -/

section DeHaanResnickCorollary4

/-- A Borel probability measure on `ℝ` supported on `ℤ` has cumulative distribution function
`cdf μ x = cdf μ (⌊x⌋ : ℝ)`. -/
theorem cdf_eq_cdf_floor_of_measure_compl_int_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (range ((↑) : ℤ → ℝ))ᶜ = 0) (x : ℝ) : cdf μ x = cdf μ (⌊x⌋ : ℝ) := by
  have hle : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hsub : Ioc (⌊x⌋ : ℝ) x ⊆ (range ((↑) : ℤ → ℝ))ᶜ := by
    rintro y ⟨hy1, hy2⟩ ⟨z, rfl⟩
    have hz_gt : ⌊x⌋ < z := by exact_mod_cast hy1
    have hz_le : z ≤ ⌊x⌋ := Int.le_floor.mpr hy2; omega
  have hreal : μ.real (Ioc (⌊x⌋ : ℝ) x) = 0 := by
    simp [measureReal_def, measure_mono_null hsub hsupp]
  rw [Measure.measureReal_Ioc_eq_cdf_sub μ hle] at hreal; linarith

/-- A Borel probability measure on `ℝ` supported on `ℤ` has survival function
`survivalFun μ x = survivalFun μ (⌊x⌋ : ℝ)`. -/
theorem survivalFun_eq_survivalFun_floor_of_measure_compl_int_eq_zero {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hsupp : μ (range ((↑) : ℤ → ℝ))ᶜ = 0) (x : ℝ) :
    survivalFun μ x = survivalFun μ (⌊x⌋ : ℝ) := by
  rw [survivalFun_def, survivalFun_def, cdf_eq_cdf_floor_of_measure_compl_int_eq_zero hsupp x]

/-- **De Haan–Resnick (1984) Corollary 4** (`ℤ`-supported form): if `μ` is supported on `ℤ` with
`rightEndpoint μ = ⊤` and `survivalFun μ ((n : ℝ) - 1) / survivalFun μ (n : ℝ) → +∞` as `n → ∞`,
then `μ` is not stochastically compact. -/
theorem not_isStochasticallyCompact_of_tendsto_survivalFun_int_div {μ : Measure ℝ}
    (hsupp : μ (range ((↑) : ℤ → ℝ))ᶜ = 0) (htop : rightEndpoint μ = ⊤)
    (hdiv : Tendsto (fun n : ℕ ↦ survivalFun μ ((n : ℝ) - 1) / survivalFun μ (n : ℝ))
      atTop atTop) : ¬ IsStochasticallyCompact μ := by
  intro hsc_ex
  obtain ⟨a, b, hsc⟩ := isStochasticallyCompact_iff.mp hsc_ex
  obtain ⟨hμ, _, hsc_sub⟩ := isStochasticallyCompactAlong_iff.mp hsc
  let _ : IsProbabilityMeasure μ := hμ
  have hS_pos (x : ℝ) : 0 < survivalFun μ x :=
    survivalFun_pos_iff_cdf_lt_one.mpr ((rightEndpoint_eq_top_iff μ).mp htop x)
  have hS_nat_zero := (tendsto_survivalFun_atTop μ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h_pred_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) - 1) atTop atTop :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).congr
      fun n ↦ by ring
  have hS_pred_zero := (tendsto_survivalFun_atTop μ).comp h_pred_atTop
  have hprod_zero : Tendsto (fun n : ℕ ↦
      Real.sqrt (survivalFun μ ((n : ℝ) - 1) * survivalFun μ (n : ℝ))) atTop (𝓝 0) := by
    have h1 := continuous_sqrt.continuousAt.tendsto.comp (hS_pred_zero.mul hS_nat_zero)
    simpa [Function.comp_def] using h1
  let kSeq : ℕ → ℕ := fun n ↦
    ⌊(Real.sqrt (survivalFun μ ((n : ℝ) - 1) * survivalFun μ (n : ℝ)))⁻¹⌋₊
  have hkSeq_atTop : Tendsto kSeq atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hprod_zero, Eventually.of_forall fun n ↦ Real.sqrt_pos.mpr (mul_pos (hS_pos _) (hS_pos _))⟩))
  have h_kS_zero : Tendsto (fun n : ℕ ↦ (kSeq n : ℝ) * survivalFun μ (n : ℝ)) atTop (𝓝 0) := by
    have h_sqrt_inv : Tendsto (fun n : ℕ ↦
        Real.sqrt (survivalFun μ (n : ℝ) / survivalFun μ ((n : ℝ) - 1))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ Real.sqrt
          ((survivalFun μ ((n : ℝ) - 1) / survivalFun μ (n : ℝ))⁻¹)) atTop (𝓝 (Real.sqrt 0)) :=
        continuous_sqrt.continuousAt.tendsto.comp (tendsto_inv_atTop_zero.comp hdiv)
      rw [Real.sqrt_zero] at h0
      exact h0.congr fun n ↦ by rw [inv_div]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_sqrt_inv
      (Eventually.of_forall fun n ↦ mul_nonneg (Nat.cast_nonneg _) (hS_pos _).le)
      (Eventually.of_forall fun n ↦ ?_)
    have hm : (kSeq n : ℝ) * survivalFun μ (n : ℝ) ≤
        (Real.sqrt (survivalFun μ ((n : ℝ) - 1) * survivalFun μ (n : ℝ)))⁻¹ *
          survivalFun μ (n : ℝ) :=
      mul_le_mul_of_nonneg_right (Nat.floor_le (inv_nonneg.mpr (Real.sqrt_nonneg _)))
        (hS_pos (n : ℝ)).le
    have heq : (Real.sqrt (survivalFun μ ((n : ℝ) - 1) * survivalFun μ (n : ℝ)))⁻¹ *
        survivalFun μ (n : ℝ) =
        Real.sqrt (survivalFun μ (n : ℝ) / survivalFun μ ((n : ℝ) - 1)) := by
      have hsq : survivalFun μ (n : ℝ) =
          Real.sqrt (survivalFun μ (n : ℝ)) * Real.sqrt (survivalFun μ (n : ℝ)) :=
        (Real.mul_self_sqrt (hS_pos (n : ℝ)).le).symm
      rw [Real.sqrt_mul (hS_pos _).le, Real.sqrt_div (hS_pos _).le]
      nth_rw 2 [hsq]
      field_simp [(Real.sqrt_pos.mpr (hS_pos _)).ne']
    exact hm.trans_eq heq
  have h_kS_pred_atTop :
      Tendsto (fun n : ℕ ↦ (kSeq n : ℝ) * survivalFun μ ((n : ℝ) - 1)) atTop atTop := by
    have h_sub_atTop : Tendsto (fun n : ℕ ↦
        Real.sqrt (survivalFun μ ((n : ℝ) - 1) / survivalFun μ (n : ℝ)) -
          survivalFun μ ((n : ℝ) - 1)) atTop atTop :=
      ((tendsto_sqrt_atTop.comp hdiv).atTop_add hS_pred_zero.neg).congr fun n ↦ by
        dsimp only [Function.comp_apply]; ring
    refine tendsto_atTop_mono (fun n ↦ ?_) h_sub_atTop
    have hlt := Nat.lt_floor_add_one
      (Real.sqrt (survivalFun μ ((n : ℝ) - 1) * survivalFun μ (n : ℝ)))⁻¹
    have hm := mul_le_mul_of_nonneg_right (show (Real.sqrt (survivalFun μ ((n : ℝ) - 1) *
      survivalFun μ (n : ℝ)))⁻¹ - 1 ≤ (kSeq n : ℝ) by dsimp only [kSeq]; linarith)
      (hS_pos ((n : ℝ) - 1)).le
    have heq : ((Real.sqrt (survivalFun μ ((n : ℝ) - 1) * survivalFun μ (n : ℝ)))⁻¹ - 1) *
        survivalFun μ ((n : ℝ) - 1) =
        Real.sqrt (survivalFun μ ((n : ℝ) - 1) / survivalFun μ (n : ℝ)) -
          survivalFun μ ((n : ℝ) - 1) := by
      have hsq : survivalFun μ ((n : ℝ) - 1) =
          Real.sqrt (survivalFun μ ((n : ℝ) - 1)) * Real.sqrt (survivalFun μ ((n : ℝ) - 1)) :=
        (Real.mul_self_sqrt (hS_pos ((n : ℝ) - 1)).le).symm
      rw [sub_mul, one_mul, Real.sqrt_mul (hS_pos _).le, Real.sqrt_div (hS_pos _).le]
      nth_rw 2 [hsq]
      field_simp [(Real.sqrt_pos.mpr (hS_pos _)).ne']
    exact heq ▸ hm
  have h_cdf_one : Tendsto (fun n : ℕ ↦ cdf μ (n : ℝ) ^ kSeq n) atTop (𝓝 1) := by
    have hsub : Tendsto (fun n : ℕ ↦ 1 - (kSeq n : ℝ) * survivalFun μ (n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub h_kS_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub
      tendsto_const_nhds (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦
        pow_le_one₀ (cdf_nonneg μ _) (cdf_le_one μ _))
    rw [← sub_sub_cancel 1 (cdf μ (n : ℝ)), ← survivalFun_def]
    have hbern := one_add_mul_le_pow (a := -survivalFun μ (n : ℝ))
      (by linarith [survivalFun_le_one μ (n : ℝ)]) (kSeq n)
    rw [show 1 + -survivalFun μ (n : ℝ) = 1 - survivalFun μ (n : ℝ) by ring] at hbern
    linarith
  have h_cdf_zero : Tendsto (fun n : ℕ ↦ cdf μ ((n : ℝ) - 1) ^ kSeq n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h_kS_pred_atTop))
      (Eventually.of_forall fun n ↦ pow_nonneg (cdf_nonneg μ _) _) (Eventually.of_forall fun n ↦ ?_)
    have h1 : cdf μ ((n : ℝ) - 1) ≤ exp (-survivalFun μ ((n : ℝ) - 1)) := by
      rw [survivalFun_def]; linarith [add_one_le_exp (-(1 - cdf μ ((n : ℝ) - 1)))]
    calc cdf μ ((n : ℝ) - 1) ^ kSeq n ≤ (exp (-survivalFun μ ((n : ℝ) - 1))) ^ kSeq n :=
        pow_le_pow_left₀ (cdf_nonneg μ _) h1 _
      _ = exp (-((kSeq n : ℝ) * survivalFun μ ((n : ℝ) - 1))) := by
        rw [← exp_nat_mul]; congr 1; ring
  let rSeq : ℕ → ℕ := Nat.rec (0 : ℕ) fun _ prev ↦
    Classical.choose (((eventually_gt_atTop prev).and
      (hkSeq_atTop.eventually (eventually_gt_atTop (kSeq prev)))).exists)
  have hrSeq_step (m : ℕ) : rSeq m < rSeq (m + 1) ∧ kSeq (rSeq m) < kSeq (rSeq (m + 1)) :=
    Classical.choose_spec (((eventually_gt_atTop (rSeq m)).and
      (hkSeq_atTop.eventually (eventually_gt_atTop (kSeq (rSeq m))))).exists)
  have hrSeq_mono : StrictMono rSeq := strictMono_nat_of_lt_succ fun m ↦ (hrSeq_step m).1
  have hk_rSeq_mono : StrictMono (kSeq ∘ rSeq) :=
    strictMono_nat_of_lt_succ fun m ↦ (hrSeq_step m).2
  obtain ⟨φ, ν, halong⟩ := hsc_sub (kSeq ∘ rSeq) hk_rSeq_mono
  obtain ⟨_, hnd, _, hns_φ, hlim⟩ := isPartialLimitDistAlong_iff.mp halong
  let _ : IsNonDegenerateLaw ν := hnd
  obtain ⟨x_star, hcont, _, _⟩ := exists_continuousAt_cdf_mem_Ioo_of_isNonDegenerateLaw (ν := ν)
  let p := cdf ν x_star
  have hcomp_tend : Tendsto (rSeq ∘ φ) atTop atTop :=
    (hrSeq_mono.comp (fun _ _ hij ↦ hk_rSeq_mono.lt_iff_lt.mp (hns_φ hij))).tendsto_atTop
  obtain ⟨j, h1_j, h0_j, hp_lo, hp_hi⟩ := ((h_cdf_one.comp hcomp_tend).eventually
    (Ioi_mem_nhds (by linarith : (1 + p) / 2 < 1)) |>.and
    (((h_cdf_zero.comp hcomp_tend).eventually (Iio_mem_nhds (by linarith : 0 < p / 2))).and
      ((hlim x_star hcont).eventually (Ioo_mem_nhds (by linarith : p / 2 < p)
        (by linarith : p < (1 + p) / 2))))).exists
  let z : ℕ := rSeq (φ j); let m : ℕ := kSeq z; let y : ℝ := b m + a m * x_star
  rcases lt_or_ge y (Nat.cast z) with hy_lt | hy_ge
  · have hfl_le : ⌊y⌋ ≤ Int.ofNat z - 1 := by
      have h_int : ⌊y⌋ < Int.ofNat z := Int.floor_lt.mpr (by simpa using hy_lt)
      omega
    have hcdf_le : cdf μ y ≤ cdf μ (Nat.cast z - 1) := by
      rw [cdf_eq_cdf_floor_of_measure_compl_int_eq_zero hsupp y]
      have hfl_real : (⌊y⌋ : ℝ) ≤ (Nat.cast z : ℝ) - 1 := by
        have h1 : (⌊y⌋ : ℝ) ≤ ((Int.ofNat z - 1 : ℤ) : ℝ) := Int.cast_le.mpr hfl_le
        simpa using h1
      exact monotone_cdf μ hfl_real
    have hpow_le := pow_le_pow_left₀ (cdf_nonneg μ _) hcdf_le m
    dsimp only [Function.comp_apply] at h0_j hp_lo; linarith [hpow_le, h0_j, hp_lo]
  · have hpow_ge := pow_le_pow_left₀ (cdf_nonneg μ _) (monotone_cdf μ hy_ge) m
    dsimp only [Function.comp_apply] at h1_j hp_hi; linarith [hpow_ge, h1_j, hp_hi]

/-- **De Haan–Resnick (1984) Corollary 4** (`ℕ`-supported form): if `μ` is supported on `ℕ` with
`rightEndpoint μ = ⊤` and `survivalFun μ ((n : ℝ) - 1) / survivalFun μ (n : ℝ) → +∞` as `n → ∞`,
then `μ` is not stochastically compact. -/
theorem not_isStochasticallyCompact_of_tendsto_survivalFun_nat_div {μ : Measure ℝ}
    (hsupp : μ (range ((↑) : ℕ → ℝ))ᶜ = 0) (htop : rightEndpoint μ = ⊤)
    (hdiv : Tendsto (fun n : ℕ ↦ survivalFun μ ((n : ℝ) - 1) / survivalFun μ (n : ℝ))
      atTop atTop) : ¬ IsStochasticallyCompact μ := by
  refine not_isStochasticallyCompact_of_tendsto_survivalFun_int_div ?_ htop hdiv
  refine measure_mono_null (fun x hx ↦ ?_) hsupp
  rintro ⟨n, rfl⟩; exact hx ⟨(n : ℤ), by simp⟩

end DeHaanResnickCorollary4

/-! ### 2. Discrete-Lattice Partial Limit Obstructions -/

section LatticePartialLimitObstruction

/-- **Convergence of types for partial limits along a shared subsequence**: if `ν` and `ν'` are
partial limit distributions of `μ` under `(a, b)` and `(a', b')` along the same strictly increasing
subsequence `ns`, then `a' (ns j) / a (ns j) → c > 0`, `(b' (ns j) - b (ns j)) / a (ns j) → d`,
and `ν' = ν.map (fun y ↦ (y - d) / c)`. -/
theorem existsUnique_tendsto_ratio_of_isPartialLimitDistAlong {μ ν ν' : Measure ℝ}
    {a b a' b' : ℕ → ℝ} {ns : ℕ → ℕ} (h1 : IsPartialLimitDistAlong μ a b ns ν)
    (h2 : IsPartialLimitDistAlong μ a' b' ns ν') :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ Tendsto (fun j ↦ a' (ns j) / a (ns j)) atTop (𝓝 p.1) ∧
      Tendsto (fun j ↦ (b' (ns j) - b (ns j)) / a (ns j)) atTop (𝓝 p.2) ∧
      ν' = ν.map (fun y ↦ (y - p.2) / p.1) := by
  obtain ⟨hμ, hν, ha, hns, _⟩ := isPartialLimitDistAlong_iff.mp h1
  obtain ⟨_, hν', ha', _, _⟩ := isPartialLimitDistAlong_iff.mp h2
  let _ : IsProbabilityMeasure μ := hμ; let _ : IsNonDegenerateLaw ν := hν
  let _ : IsNonDegenerateLaw ν' := hν'; let _ : IsProbabilityMeasure ν := hν.toIsProbabilityMeasure
  let _ : IsProbabilityMeasure ν' := hν'.toIsProbabilityMeasure
  let ns' : ℕ → ℕ := fun j ↦ ns (j + 1)
  have hns' : StrictMono ns' := hns.comp (fun _ _ hlt ↦ Nat.add_lt_add_right hlt 1)
  have hpos : ∀ j, 0 < ns' j := fun j ↦ (Nat.zero_le (ns 0)).trans_lt (hns (Nat.zero_lt_succ j))
  have hlim1 := ((isPartialLimitDistAlong_iff_tendsto_probMeasure ha hns' hpos).mp
    (h1.comp_strictMono (fun _ _ hlt ↦ Nat.add_lt_add_right hlt 1))).2
  have hlim2 := ((isPartialLimitDistAlong_iff_tendsto_probMeasure ha' hns' hpos).mp
    (h2.comp_strictMono (fun _ _ hlt ↦ Nat.add_lt_add_right hlt 1))).2
  let M : ℕ → Measure ℝ := fun j ↦ normalizedBlockMaxMeasure μ (ns' j) 1 0
  have hM_prob : ∀ j, IsProbabilityMeasure (M j) := fun j ↦
    isProbabilityMeasure_normalizedBlockMaxMeasure (hpos j) 1 0
  let νP : ProbabilityMeasure ℝ := ⟨ν, inferInstance⟩
  let νP' : ProbabilityMeasure ℝ := ⟨ν', inferInstance⟩
  have hνP_nd : IsNonDegenerateLaw (νP : Measure ℝ) := hν
  have hνP'_nd : IsNonDegenerateLaw (νP' : Measure ℝ) := hν'
  have hlim1_M : Tendsto (β := ProbabilityMeasure ℝ)
      (fun j ↦ (⟨(M j).map (fun x ↦ (x - b (ns' j)) / a (ns' j)), inferInstance⟩ :
        ProbabilityMeasure ℝ)) atTop (𝓝 νP) :=
    hlim1.congr fun j ↦ ProbabilityMeasure.toMeasure_injective <| by
      dsimp only [M]; rw [coe_normalizedBlockMaxProbMeasure]
      exact normalizedBlockMaxMeasure_eq_map_sub_div μ (hpos j) (a (ns' j)) (b (ns' j))
  have hlim2_M : Tendsto (β := ProbabilityMeasure ℝ)
      (fun j ↦ (⟨(M j).map (fun x ↦ (x - b' (ns' j)) / a' (ns' j)), inferInstance⟩ :
        ProbabilityMeasure ℝ)) atTop (𝓝 νP') :=
    hlim2.congr fun j ↦ ProbabilityMeasure.toMeasure_injective <| by
      dsimp only [M]; rw [coe_normalizedBlockMaxProbMeasure]
      exact normalizedBlockMaxMeasure_eq_map_sub_div μ (hpos j) (a' (ns' j)) (b' (ns' j))
  obtain ⟨⟨c, d⟩, ⟨hc, hrat, hshift, hmap⟩, huniq⟩ :=
    existsUnique_tendsto_ratio_of_tendsto_map_sub_div
      (ν := νP) (ν' := νP')
      (fun j ↦ ha (ns' j) (hpos j)) (fun j ↦ ha' (ns' j) (hpos j)) hlim1_M hlim2_M
  refine ⟨(c, d), ⟨hc, (tendsto_add_atTop_iff_nat 1).mp hrat,
    (tendsto_add_atTop_iff_nat 1).mp hshift, hmap⟩, ?_⟩
  rintro ⟨c', d'⟩ ⟨hc', hrat', hshift', hmap'⟩
  exact huniq (c', d') ⟨hc', (tendsto_add_atTop_iff_nat 1).mpr hrat',
    (tendsto_add_atTop_iff_nat 1).mpr hshift', hmap'⟩

/-- Two partial limit distributions of `μ` along the same subsequence have the same positive
affine type. -/
theorem samePosAffineType_of_isPartialLimitDistAlong {μ ν ν' : Measure ℝ} {a b a' b' : ℕ → ℝ}
    {ns : ℕ → ℕ} (h1 : IsPartialLimitDistAlong μ a b ns ν)
    (h2 : IsPartialLimitDistAlong μ a' b' ns ν') : SamePosAffineType ν ν' := by
  obtain ⟨⟨c, d⟩, ⟨hc, _, _, heq⟩, _⟩ := existsUnique_tendsto_ratio_of_isPartialLimitDistAlong h1 h2
  rw [samePosAffineType_iff]
  refine ⟨c⁻¹, inv_pos.mpr hc, -d / c, ?_⟩; rw [heq]; congr 1; ext y; field_simp [hc.ne']; ring

private lemma nullSingletonClass_map_pos_affine_iff {ν : Measure ℝ} {c d : ℝ} (hc : 0 < c) :
    NullSingletonClass (ν.map (fun y ↦ (y - d) / c)) ↔ NullSingletonClass ν := by
  constructor
  · intro _; refine ⟨fun x ↦ ?_⟩
    have hpre : (fun y : ℝ ↦ (y - d) / c) ⁻¹' {(x - d) / c} = {x} := by
      ext y; simp only [mem_preimage, mem_singleton_iff]
      exact ⟨fun h ↦ by field_simp [hc.ne'] at h; linarith, fun h ↦ h ▸ rfl⟩
    have hmeas : (ν.map (fun y ↦ (y - d) / c)) {(x - d) / c} = 0 := measure_singleton _
    rwa [Measure.map_apply (by fun_prop) (measurableSet_singleton _), hpre] at hmeas
  · intro _; refine ⟨fun x ↦ ?_⟩
    have hpre : (fun y : ℝ ↦ (y - d) / c) ⁻¹' {x} = {d + c * x} := by
      ext y; simp only [mem_preimage, mem_singleton_iff]
      exact ⟨fun h ↦ by field_simp [hc.ne'] at h; linarith,
        fun h ↦ by rw [h]; field_simp [hc.ne']; ring⟩
    have hm := Measure.map_apply (μ := ν) (f := fun y : ℝ ↦ (y - d) / c) (by fun_prop)
      (measurableSet_singleton x)
    rw [hm, hpre]; exact measure_singleton _

/-- **Discrete-lattice partial-limit obstruction (bounded scale)**: if `μ` is supported on `ℤ`,
`ν` is a partial limit distribution of `μ` under `(a, b)` along `ns`, and the scales `a (ns j)`
eventually lie in `[m, M]` with `0 < m`, then `ν` is not atomless (`¬ NullSingletonClass ν`). -/
theorem not_nullSingletonClass_of_isPartialLimitDistAlong_int {μ ν : Measure ℝ}
    {a b : ℕ → ℝ} {ns : ℕ → ℕ} (hsupp : μ (range ((↑) : ℤ → ℝ))ᶜ = 0)
    (hpart : IsPartialLimitDistAlong μ a b ns ν)
    (hm : ∃ m M : ℝ, 0 < m ∧ ∀ᶠ j in atTop, m ≤ a (ns j) ∧ a (ns j) ≤ M) :
    ¬ NullSingletonClass ν := by
  intro hnoatoms; obtain ⟨hμ, hν, _, _, hlim⟩ := isPartialLimitDistAlong_iff.mp hpart
  let _ : IsProbabilityMeasure μ := hμ; let _ : IsNonDegenerateLaw ν := hν
  let _ : IsProbabilityMeasure ν := hν.toIsProbabilityMeasure
  let _ : NullSingletonClass ν := hnoatoms
  have hcont : Continuous (cdf ν) := Measure.continuous_cdf_of_noAtoms ν
  obtain ⟨m, M, hm_pos, hm_ev⟩ := hm
  let θ : ℕ → ℝ := fun j ↦ Int.fract (b (ns j)); let k : ℕ → ℤ := fun j ↦ ⌊b (ns j)⌋
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp hm_ev
  have hmem (i : ℕ) : (a (ns (J₀ + i)), θ (J₀ + i)) ∈ Icc m M ×ˢ Icc (0 : ℝ) 1 :=
    ⟨hJ₀ (J₀ + i) (Nat.le_add_right J₀ i), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩
  obtain ⟨⟨α, θ_lim⟩, ⟨hα_mem, _⟩, ψ, hψ, hp_lim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).isSeqCompact hmem
  have hα_pos : 0 < α := hm_pos.trans_le hα_mem.1; let φ : ℕ → ℕ := fun i ↦ J₀ + ψ i
  have hφ_atTop : Tendsto φ atTop atTop :=
    (tendsto_add_atTop_nat J₀).comp hψ.tendsto_atTop |>.congr fun i ↦ Nat.add_comm _ _
  have hα_lim : Tendsto (fun i ↦ a (ns (φ i))) atTop (𝓝 α) :=
    continuous_fst.continuousAt.tendsto.comp hp_lim
  have hθ_lim : Tendsto (fun i ↦ θ (φ i)) atTop (𝓝 θ_lim) :=
    continuous_snd.continuousAt.tendsto.comp hp_lim
  have hF_const (q : ℤ) : cdf ν (((q : ℝ) - θ_lim) / α) = cdf ν (((q : ℝ) + 1 - θ_lim) / α) := by
    have h_open (x₁ x₂ : ℝ) (hx₁ : x₁ ∈ Ioo (((q : ℝ) - θ_lim) / α) (((q : ℝ) + 1 - θ_lim) / α))
        (hx₂ : x₂ ∈ Ioo (((q : ℝ) - θ_lim) / α) (((q : ℝ) + 1 - θ_lim) / α)) :
        cdf ν x₁ = cdf ν x₂ := by
      have h_in (x : ℝ) (hx : x ∈ Ioo (((q : ℝ) - θ_lim) / α) (((q : ℝ) + 1 - θ_lim) / α)) :
          ∀ᶠ i in atTop,
            (q : ℝ) < θ (φ i) + a (ns (φ i)) * x ∧ θ (φ i) + a (ns (φ i)) * x < (q : ℝ) + 1 :=
        (hθ_lim.add (hα_lim.mul tendsto_const_nhds)).eventually (Ioo_mem_nhds
          (by linarith [(div_lt_iff₀ hα_pos).mp hx.1])
          (by linarith [(lt_div_iff₀ hα_pos).mp hx.2]))
      have h_eq_ev : ∀ᶠ i in atTop,
          cdf μ (b (ns (φ i)) + a (ns (φ i)) * x₁) ^ ns (φ i) =
            cdf μ (b (ns (φ i)) + a (ns (φ i)) * x₂) ^ ns (φ i) := by
        filter_upwards [h_in x₁ hx₁, h_in x₂ hx₂] with i h1 h2
        have hfl_eq (x : ℝ) (hx_in : (q : ℝ) < θ (φ i) + a (ns (φ i)) * x ∧
            θ (φ i) + a (ns (φ i)) * x < (q : ℝ) + 1) :
            ⌊b (ns (φ i)) + a (ns (φ i)) * x⌋ = k (φ i) + q := by
          have hdec : b (ns (φ i)) + a (ns (φ i)) * x =
              ((k (φ i) + q : ℤ) : ℝ) + (θ (φ i) + a (ns (φ i)) * x - (q : ℝ)) := by
            dsimp only [k, θ]; push_cast; linarith [Int.floor_add_fract (b (ns (φ i)))]
          rw [hdec]; exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
        rw [cdf_eq_cdf_floor_of_measure_compl_int_eq_zero hsupp (b (ns (φ i)) + a (ns (φ i)) * x₁),
          cdf_eq_cdf_floor_of_measure_compl_int_eq_zero hsupp (b (ns (φ i)) + a (ns (φ i)) * x₂),
          hfl_eq x₁ h1, hfl_eq x₂ h2]
      exact tendsto_nhds_unique ((hlim x₁ hcont.continuousAt).comp hφ_atTop)
        (((hlim x₂ hcont.continuousAt).comp hφ_atTop).congr' (h_eq_ev.mono fun _ h ↦ h.symm))
    let l : ℝ := ((q : ℝ) - θ_lim) / α; let r : ℝ := ((q : ℝ) + 1 - θ_lim) / α
    have hlr : l < r := div_lt_div_of_pos_right (by linarith) hα_pos
    let mid : ℝ := (l + r) / 2
    have hmid_mem : mid ∈ Ioo (((q : ℝ) - θ_lim) / α) (((q : ℝ) + 1 - θ_lim) / α) := by
      change l < mid ∧ mid < r; dsimp only [mid]; constructor <;> linarith
    have hl_eq_mid := tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (Filter.Eventually.mono (Ioo_mem_nhdsGT hlr) fun t ht ↦
        (h_open t mid ht hmid_mem).symm))
    have hr_eq_mid := tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (Filter.Eventually.mono (Ioo_mem_nhdsLT hlr) fun t ht ↦
        (h_open t mid ht hmid_mem).symm))
    exact hl_eq_mid.trans hr_eq_mid.symm
  have hF_nat (n : ℕ) : cdf ν (((n : ℝ) - θ_lim) / α) = cdf ν (-θ_lim / α) ∧
      cdf ν ((-(n : ℝ) - θ_lim) / α) = cdf ν (-θ_lim / α) := by
    induction n with
    | zero => simp
    | succ n ih =>
      refine ⟨?_, ?_⟩
      · have h := hF_const (n : ℤ); push_cast at h ⊢; linarith [ih.1]
      · have h := hF_const (-(n + 1 : ℤ)); push_cast at h ⊢
        rw [show (-(n + 1 : ℝ) + 1 - θ_lim) / α = (-(n : ℝ) - θ_lim) / α by ring] at h
        rw [show (-(n + 1 : ℝ) - θ_lim) / α = (-((n : ℝ) + 1) - θ_lim) / α by ring] at h
        linarith [ih.2]
  have h_top : Tendsto (fun n : ℕ ↦ ((n : ℝ) - θ_lim) / α) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + (-θ_lim)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
    exact (h1.congr fun n ↦ by ring).atTop_div_const hα_pos
  have h_bot : Tendsto (fun n : ℕ ↦ (-(n : ℝ) - θ_lim) / α) atTop atBot := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + θ_lim) / α) atTop atTop :=
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds).atTop_div_const hα_pos
    exact (tendsto_neg_atTop_atBot.comp h1).congr fun n ↦ by dsimp only [Function.comp_apply]; ring
  have h1_eq : cdf ν (-θ_lim / α) = 1 := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun n ↦ (hF_nat n).1.symm) ((tendsto_cdf_atTop ν).comp h_top)
  have h0_eq : cdf ν (-θ_lim / α) = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun n ↦ (hF_nat n).2.symm) ((tendsto_cdf_atBot ν).comp h_bot)
  linarith

/-- Under the hypotheses of `not_nullSingletonClass_of_isPartialLimitDistAlong_int`, no partial
limit `ν` can equal any Gumbel law `gumbelMeasure loc scale` (`0 < scale`). -/
theorem ne_gumbelMeasure_of_isPartialLimitDistAlong_int {μ ν : Measure ℝ}
    {a b : ℕ → ℝ} {ns : ℕ → ℕ} (hsupp : μ (range ((↑) : ℤ → ℝ))ᶜ = 0)
    (hpart : IsPartialLimitDistAlong μ a b ns ν)
    (hm : ∃ m M : ℝ, 0 < m ∧ ∀ᶠ j in atTop, m ≤ a (ns j) ∧ a (ns j) ≤ M)
    (loc scale : ℝ) : ν ≠ gumbelMeasure loc scale := by
  intro heq; apply not_nullSingletonClass_of_isPartialLimitDistAlong_int hsupp hpart hm
  rw [heq, ← generalizedExtremeValueMeasure_zero loc scale]; infer_instance

/-- **Scale-free discrete-lattice partial-limit obstruction via convergence of types**: if `μ` is
supported on `ℤ`, `ν` is any partial limit distribution of `μ` under `(a, b)` along `ns` (with no
boundedness hypothesis on `a`), and there exist `a', b', ν'` forming a partial limit distribution
along the same subsequence `ns` with scales `a' (ns j)` bounded in `[m, M]` (`0 < m`), then `ν`
is not atomless (`¬ NullSingletonClass ν`). -/
theorem not_nullSingletonClass_of_isPartialLimitDistAlong_of_bdd {μ ν ν' : Measure ℝ}
    {a b a' b' : ℕ → ℝ} {ns : ℕ → ℕ} (hsupp : μ (range ((↑) : ℤ → ℝ))ᶜ = 0)
    (hpart : IsPartialLimitDistAlong μ a b ns ν)
    (hpart' : IsPartialLimitDistAlong μ a' b' ns ν')
    (hm : ∃ m M : ℝ, 0 < m ∧ ∀ᶠ j in atTop, m ≤ a' (ns j) ∧ a' (ns j) ≤ M) :
    ¬ NullSingletonClass ν := by
  intro hnoatoms; obtain ⟨⟨c, d⟩, ⟨hc, _, _, hmap⟩, _⟩ :=
    existsUnique_tendsto_ratio_of_isPartialLimitDistAlong hpart hpart'
  apply not_nullSingletonClass_of_isPartialLimitDistAlong_int hsupp hpart' hm
  rw [hmap]; exact (nullSingletonClass_map_pos_affine_iff hc).mpr hnoatoms

/-- Scale-free Gumbel exclusion for partial limits of `ℤ`-supported laws along any subsequence
admitting a bounded-scale partial limit. -/
theorem ne_gumbelMeasure_of_isPartialLimitDistAlong_of_bdd {μ ν ν' : Measure ℝ}
    {a b a' b' : ℕ → ℝ} {ns : ℕ → ℕ} (hsupp : μ (range ((↑) : ℤ → ℝ))ᶜ = 0)
    (hpart : IsPartialLimitDistAlong μ a b ns ν)
    (hpart' : IsPartialLimitDistAlong μ a' b' ns ν')
    (hm : ∃ m M : ℝ, 0 < m ∧ ∀ᶠ j in atTop, m ≤ a' (ns j) ∧ a' (ns j) ≤ M)
    (loc scale : ℝ) : ν ≠ gumbelMeasure loc scale := by
  intro heq; apply not_nullSingletonClass_of_isPartialLimitDistAlong_of_bdd hsupp hpart hpart' hm
  rw [heq, ← generalizedExtremeValueMeasure_zero loc scale]; infer_instance

/-- Global-scale version of `not_nullSingletonClass_of_isPartialLimitDistAlong_int` for
`IsPartialLimitDist μ a b ν` when `a k ∈ [m, M]` eventually as `k → ∞` (`0 < m`). -/
theorem not_nullSingletonClass_of_isPartialLimitDist_int {μ ν : Measure ℝ} {a b : ℕ → ℝ}
    (hsupp : μ (range ((↑) : ℤ → ℝ))ᶜ = 0) (hpart : IsPartialLimitDist μ a b ν)
    (hm : ∃ m M : ℝ, 0 < m ∧ ∀ᶠ k in atTop, m ≤ a k ∧ a k ≤ M) : ¬ NullSingletonClass ν := by
  obtain ⟨ns, halong⟩ := isPartialLimitDist_iff_exists_along.mp hpart
  obtain ⟨_, _, _, hns, _⟩ := isPartialLimitDistAlong_iff.mp halong
  obtain ⟨m, M, hm_pos, hm_ev⟩ := hm
  exact not_nullSingletonClass_of_isPartialLimitDistAlong_int hsupp halong
    ⟨m, M, hm_pos, hns.tendsto_atTop.eventually hm_ev⟩

/-- Global-scale Gumbel exclusion for `IsPartialLimitDist μ a b ν` when `μ` is `ℤ`-supported and
`a k ∈ [m, M]` eventually (`0 < m`). -/
theorem ne_gumbelMeasure_of_isPartialLimitDist_int {μ ν : Measure ℝ} {a b : ℕ → ℝ}
    (hsupp : μ (range ((↑) : ℤ → ℝ))ᶜ = 0) (hpart : IsPartialLimitDist μ a b ν)
    (hm : ∃ m M : ℝ, 0 < m ∧ ∀ᶠ k in atTop, m ≤ a k ∧ a k ≤ M)
    (loc scale : ℝ) : ν ≠ gumbelMeasure loc scale := by
  intro heq; apply not_nullSingletonClass_of_isPartialLimitDist_int hsupp hpart hm
  rw [heq, ← generalizedExtremeValueMeasure_zero loc scale]; infer_instance

end LatticePartialLimitObstruction

/-! ### 3. Exponential and Inverse-Factorial Benchmark Witnesses -/

section BenchmarkWitnesses

private lemma setIntegral_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) (x : ℝ) :
    ∫ y in Ioi x, exp (-c * y) = exp (-c * x) / c := by
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hc) x, div_neg, neg_div, neg_neg]

/-- Positive benchmark witness: every positive-rate exponential distribution `expMeasure r`
(`0 < r`) satisfies de Haan–Resnick Theorem 4 with `δ = 2` and is stochastically compact. -/
theorem isStochasticallyCompact_expMeasure {r : ℝ} (hr : 0 < r) :
    IsStochasticallyCompact (expMeasure r) := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have htop : rightEndpoint (expMeasure r) = ⊤ :=
    (rightEndpoint_eq_top_iff _).mpr (cdf_expMeasure_lt_one hr)
  have hint_id : IntegrableOn (fun y ↦ survivalFun (expMeasure r) y ^ ((2 : ℝ) - 1)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0).congr_fun (fun y (hy : 0 < y) ↦ by
      rw [show (2 : ℝ) - 1 = 1 by norm_num, rpow_one,
        survivalFun_expMeasure_of_nonneg hr hy.le]) measurableSet_Ioi
  have hratio : ∀ x ≥ 0, (∫ y in Ioi x, survivalFun (expMeasure r) y ^ (2 : ℝ)) /
      (survivalFun (expMeasure r) x *
        ∫ y in Ioi x, survivalFun (expMeasure r) y ^ ((2 : ℝ) - 1)) = 1 / 2 := fun x hx ↦ by
    have hI_eq : ∫ y in Ioi x, survivalFun (expMeasure r) y ^ ((2 : ℝ) - 1) =
        exp (-r * x) / r := by
      rw [setIntegral_congr_fun measurableSet_Ioi (fun y (hy : x < y) ↦ by
        rw [show (2 : ℝ) - 1 = 1 by norm_num, rpow_one,
          survivalFun_expMeasure_of_nonneg hr (hx.trans hy.le)]),
        setIntegral_exp_neg_mul_Ioi hr x]
    have hJ_eq : ∫ y in Ioi x, survivalFun (expMeasure r) y ^ (2 : ℝ) =
        exp (-(2 * r) * x) / (2 * r) := by
      have hcongr : EqOn (fun y : ℝ ↦ survivalFun (expMeasure r) y ^ (2 : ℝ))
          (fun y : ℝ ↦ exp (-(2 * r) * y)) (Ioi x) := fun y (hy : x < y) ↦ by
        dsimp only
        rw [survivalFun_expMeasure_of_nonneg hr (hx.trans hy.le),
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, ← exp_nat_mul]
        congr 1; push_cast; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
        setIntegral_exp_neg_mul_Ioi (by linarith : 0 < 2 * r) x]
    rw [hJ_eq, hI_eq, survivalFun_expMeasure_of_nonneg hr hx,
      show exp (-(2 * r) * x) = exp (-r * x) * exp (-r * x) by rw [← exp_add]; congr 1; ring]
    field_simp [hr.ne', (exp_pos (-r * x)).ne']
  have hconst : (fun x : ℝ ↦ (∫ y in Ioi x, survivalFun (expMeasure r) y ^ (2 : ℝ)) /
      (survivalFun (expMeasure r) x *
        ∫ y in Ioi x, survivalFun (expMeasure r) y ^ ((2 : ℝ) - 1))) =ᶠ[atTop]
      fun _ ↦ (1 / 2 : ℝ) := eventually_atTop.mpr ⟨0, hratio⟩
  refine isStochasticallyCompact_of_integral_survivalFun_ratio_bounds (expMeasure r) htop
    (by norm_num : (1 : ℝ) < 2) hint_id ?_ ?_
  · rw [liminf_congr hconst, liminf_const]; norm_num
  · rw [limsup_congr hconst, limsup_const]; norm_num

/-- The *inverse-factorial law* on `ℝ`: the discrete probability measure
`∑' n : ℕ, ENNReal.ofReal ((n ! : ℝ)⁻¹ - ((n + 1)! : ℝ)⁻¹) • Measure.dirac (n : ℝ)` supported on `ℕ`
with survival probability `survivalFun invFactorialLaw n = ((n + 1)! : ℝ)⁻¹`. -/
noncomputable def invFactorialLaw : Measure ℝ :=
  Measure.sum fun n : ℕ ↦
    ENNReal.ofReal (((n.factorial : ℝ)⁻¹ - ((n + 1).factorial : ℝ)⁻¹)) • Measure.dirac (n : ℝ)

/-- Definitional unfolding of `invFactorialLaw`. -/
theorem invFactorialLaw_def : invFactorialLaw = Measure.sum fun n : ℕ ↦
    ENNReal.ofReal (((n.factorial : ℝ)⁻¹ - ((n + 1).factorial : ℝ)⁻¹)) • Measure.dirac (n : ℝ) :=
  (rfl)

private lemma invFactorial_weight_nonneg (n : ℕ) :
    0 ≤ (n.factorial : ℝ)⁻¹ - ((n + 1).factorial : ℝ)⁻¹ :=
  sub_nonneg.mpr (inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))
    (by exact_mod_cast Nat.factorial_le (Nat.le_succ n)))

private lemma invFactorial_weight_sum_range (N : ℕ) :
    ∑ n ∈ Finset.range N, ((n.factorial : ℝ)⁻¹ - ((n + 1).factorial : ℝ)⁻¹) =
      1 - (N.factorial : ℝ)⁻¹ := by
  induction N with | zero => simp | succ N ih => rw [Finset.sum_range_succ, ih]; ring

/-- `invFactorialLaw` is a Borel probability measure on `ℝ`. -/
instance isProbabilityMeasure_invFactorialLaw : IsProbabilityMeasure invFactorialLaw := by
  refine ⟨?_⟩; rw [invFactorialLaw_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, mem_univ, indicator_of_mem, Pi.one_apply, mul_one]
  have hhas : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ - ((n + 1).factorial : ℝ)⁻¹) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg invFactorial_weight_nonneg]
    have hlim : Tendsto (fun N : ℕ ↦ 1 - (N.factorial : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
        (fun N : ℕ ↦ by exact_mod_cast Nat.self_le_factorial N)
        (tendsto_natCast_atTop_atTop (R := ℝ))))
    rw [sub_zero] at hlim
    exact hlim.congr fun N ↦ (invFactorial_weight_sum_range N).symm
  rw [← ENNReal.ofReal_tsum_of_nonneg invFactorial_weight_nonneg hhas.summable, hhas.tsum_eq,
    ENNReal.ofReal_one]

/-- `invFactorialLaw` assigns zero measure to the complement of `(range ((↑) : ℕ → ℝ))`. -/
theorem invFactorialLaw_compl_nat_eq_zero : invFactorialLaw (range ((↑) : ℕ → ℝ))ᶜ = 0 := by
  rw [invFactorialLaw_def, Measure.sum_apply _
    (MeasurableSet.compl (Set.Countable.measurableSet (countable_range _)))]
  refine tsum_eq_zero_iff.mpr fun n ↦ ?_
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _
    (MeasurableSet.compl (Set.Countable.measurableSet (countable_range _))),
    indicator_of_notMem (by simp), mul_zero]

/-- Explicit cumulative distribution function of `invFactorialLaw` at natural points `n : ℕ`:
`cdf invFactorialLaw n = 1 - ((n + 1)! : ℝ)⁻¹`. -/
theorem cdf_invFactorialLaw_nat (n : ℕ) :
    cdf invFactorialLaw (n : ℝ) = 1 - ((n + 1).factorial : ℝ)⁻¹ := by
  rw [cdf_eq_real, measureReal_def, invFactorialLaw_def, Measure.sum_apply _ measurableSet_Iic]
  have hterm (k : ℕ) : (ENNReal.ofReal ((k.factorial : ℝ)⁻¹ - ((k + 1).factorial : ℝ)⁻¹) •
      Measure.dirac (k : ℝ)) (Iic (n : ℝ)) =
      if k ≤ n then ENNReal.ofReal ((k.factorial : ℝ)⁻¹ - ((k + 1).factorial : ℝ)⁻¹) else 0 := by
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Iic]
    by_cases hk : k ≤ n
    · rw [ite_eq_left hk, indicator_of_mem (mem_Iic.mpr (by exact_mod_cast hk)),
        Pi.one_apply, mul_one]
    · rw [ite_eq_right hk, indicator_of_notMem (mem_Iic.not.mpr (by exact_mod_cast hk)), mul_zero]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ ite_eq_right (by
    rw [Finset.mem_range, not_lt] at hk; omega)]
  have hsum_eq : ∑ k ∈ Finset.range (n + 1),
      (if k ≤ n then ENNReal.ofReal ((k.factorial : ℝ)⁻¹ - ((k + 1).factorial : ℝ)⁻¹) else 0) =
      ∑ k ∈ Finset.range (n + 1),
        ENNReal.ofReal ((k.factorial : ℝ)⁻¹ - ((k + 1).factorial : ℝ)⁻¹) :=
    Finset.sum_congr rfl fun k hk ↦ ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  rw [hsum_eq, ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ invFactorial_weight_nonneg k,
    invFactorial_weight_sum_range (n + 1), ENNReal.toReal_ofReal]
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos (n + 1)))

/-- Explicit survival probability of `invFactorialLaw` at natural points `n : ℕ`:
`survivalFun invFactorialLaw n = ((n + 1)! : ℝ)⁻¹`. -/
theorem survivalFun_invFactorialLaw_nat (n : ℕ) :
    survivalFun invFactorialLaw (n : ℝ) = ((n + 1).factorial : ℝ)⁻¹ := by
  rw [survivalFun_def, cdf_invFactorialLaw_nat]; ring

/-- `invFactorialLaw` has infinite right endpoint (`rightEndpoint invFactorialLaw = ⊤`). -/
theorem rightEndpoint_invFactorialLaw : rightEndpoint invFactorialLaw = ⊤ := by
  rw [rightEndpoint_eq_top_iff]; intro x; obtain ⟨n, hn⟩ := exists_nat_ge x
  refine lt_of_le_of_lt (monotone_cdf invFactorialLaw hn) ?_; rw [cdf_invFactorialLaw_nat]
  have hpos : (0 : ℝ) < ((n + 1).factorial : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos (n + 1)))
  linarith

/-- `invFactorialLaw` is a non-degenerate Borel probability law on `ℝ`. -/
theorem isNonDegenerateLaw_invFactorialLaw : IsNonDegenerateLaw invFactorialLaw :=
  isNonDegenerateLaw_iff_exists_cdf_mem_Ioo.mpr ⟨(1 : ℕ),
    by rw [cdf_invFactorialLaw_nat 1]; norm_num [Nat.factorial],
    by rw [cdf_invFactorialLaw_nat 1]; norm_num [Nat.factorial]⟩

/-- Negative benchmark witness: `invFactorialLaw` is not stochastically compact. -/
theorem not_isStochasticallyCompact_invFactorialLaw :
    ¬ IsStochasticallyCompact invFactorialLaw := by
  refine not_isStochasticallyCompact_of_tendsto_survivalFun_nat_div
    invFactorialLaw_compl_nat_eq_zero rightEndpoint_invFactorialLaw ?_
  have h_eq : ∀ᶠ n : ℕ in atTop,
      survivalFun invFactorialLaw ((n : ℝ) - 1) / survivalFun invFactorialLaw (n : ℝ) =
        (n : ℝ) + 1 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    rw [show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring,
      survivalFun_invFactorialLaw_nat m, survivalFun_invFactorialLaw_nat (m + 1),
      div_eq_mul_inv, inv_inv, Nat.factorial_succ (m + 1), Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hfac : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    field_simp [hfac]
  exact ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds).congr'
    (h_eq.mono fun _ h ↦ h.symm)

/-- `invFactorialLaw` does not belong to the maximum domain of attraction of any non-degenerate
probability measure `ν` on `ℝ`. -/
theorem not_inMaxDomainOfAttraction_invFactorialLaw (ν : Measure ℝ) [IsNonDegenerateLaw ν] :
    ¬ InMaxDomainOfAttraction invFactorialLaw ν :=
  fun h ↦ not_isStochasticallyCompact_invFactorialLaw h.isStochasticallyCompact

end BenchmarkWitnesses

end ProbabilityTheory
