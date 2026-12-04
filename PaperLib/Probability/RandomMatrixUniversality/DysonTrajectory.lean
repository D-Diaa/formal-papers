/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.CoupledDysonFlow
public import PaperLib.Probability.RandomMatrixUniversality.LevelRepulsion
public import PaperLib.Probability.RandomMatrixUniversality.BeyRigidity

/-!
# Dyson Chain Trajectory Estimates: Maximal Inequalities and Trajectory Rigidity

This file establishes pathwise and probabilistic trajectory estimates for the discrete-time
coupled Dyson Ornstein--Uhlenbeck chain `dysonChain`:
1. Discrete exponential Doob maximal inequality in `lintegral` for weighted i.i.d. Gaussian sums
   (`prob_max_partial_sum_gaussian_ge_le`, `prob_max_coord_sum_dysonChainMeasure_ge_le`).
2. Closed-form matrix OU window oscillation bound (`prob_matrixOUChain_noise_window_gt_le`).
3. Uniform-in-`K` trajectory bulk rigidity for the stationary GUE chain
   (`prob_dysonChain_gue_fine_rigidity_compl_le`).
-/

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal BigOperators Matrix ComplexConjugate

@[expose] public section

namespace ProbabilityTheory

/-! ### Section 1: Discrete exponential Doob maximal inequality -/

section GaussianDoobMaximal

/-- Exact `lintegral` exponential moment of a standard real Gaussian `gaussianReal 0 1`. -/
@[simp]
theorem lintegral_gaussianReal_exp_mul (θ : ℝ) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (θ * x)) ∂(gaussianReal 0 1) =
      ENNReal.ofReal (Real.exp (θ ^ 2 / 2)) := by
  have hint := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) θ
  have hnonneg : 0 ≤ᵐ[gaussianReal 0 1] fun x : ℝ ↦ Real.exp (θ * x) :=
    Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg]
  have hmgf : ∫ x : ℝ, Real.exp (θ * x) ∂(gaussianReal 0 1) =
      mgf id (gaussianReal 0 1) θ := rfl
  rw [hmgf, mgf_id_gaussianReal]
  simp only [zero_mul, NNReal.coe_one, one_mul, zero_add]

/-- Factorization of `lintegral` for a prefix-measurable function multiplied by an exponential of
a suffix linear combination of i.i.d. standard Gaussians. -/
theorem lintegral_prefix_mul_exp_suffix {n : ℕ} :
    ∀ (k : ℕ), k ≤ n → ∀ (c : Fin n → ℝ) (θ : ℝ)
      (f : (Fin n → ℝ) → ℝ≥0∞), Measurable f →
      (∀ x y : Fin n → ℝ, (∀ j : Fin n, j.val < k → x j = y j) → f x = f y) →
      ∫⁻ x, f x * ENNReal.ofReal (Real.exp (θ *
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val), c j * x j))
          ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) =
        (∫⁻ x, f x ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) *
          ENNReal.ofReal (Real.exp (θ ^ 2 / 2 *
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val), (c j) ^ 2)) := by
  induction n with
  | zero =>
    intro k hk c θ f _ _
    simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.sum_empty, mul_zero,
      Real.exp_zero, ENNReal.ofReal_one, mul_one]
  | succ n ih =>
    intro k hk c θ f hf_meas hf_pref
    by_cases hkn : k = n + 1
    · subst hkn
      have hempty : Finset.univ.filter (fun j : Fin (n + 1) ↦ n + 1 ≤ j.val) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_le]; exact j.isLt
      simp only [hempty, Finset.sum_empty, mul_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one]
    · have hk_le : k ≤ n := by omega
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
      have hmp := measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) (Fin.last n)
      let μn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
      let f' : (Fin n → ℝ) → ℝ≥0∞ := fun x' ↦ f (e.symm (0, x'))
      have hf'_meas : Measurable f' :=
        hf_meas.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id))
      have he_last : ∀ (y : ℝ) (x' : Fin n → ℝ), e.symm (y, x') (Fin.last n) = y := fun y x' ↦
        congrArg Prod.fst (e.apply_symm_apply (y, x'))
      have he_cast : ∀ (y : ℝ) (x' : Fin n → ℝ) (j : Fin n),
          e.symm (y, x') j.castSucc = x' j := fun y x' j ↦ by
        simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, ← Fin.succAbove_last]
        exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) (Fin.last n) y x' j
      have hf'_eq : ∀ (y : ℝ) (x' : Fin n → ℝ), f (e.symm (y, x')) = f' x' := by
        intro y x'
        refine hf_pref _ _ fun j hj ↦ ?_
        have hj_lt : j.val < n := lt_of_lt_of_le hj hk_le
        have hcast : j = (⟨j.val, hj_lt⟩ : Fin n).castSucc := by ext; rfl
        rw [hcast, he_cast, he_cast]
      have hf'_pref : ∀ x' y' : Fin n → ℝ,
          (∀ j : Fin n, j.val < k → x' j = y' j) → f' x' = f' y' := by
        intro x' y' hxy
        refine hf_pref _ _ fun j hj ↦ ?_
        have hj_lt : j.val < n := lt_of_lt_of_le hj hk_le
        have hcast : j = (⟨j.val, hj_lt⟩ : Fin n).castSucc := by ext; rfl
        rw [hcast, he_cast, he_cast]
        exact hxy ⟨j.val, hj_lt⟩ hj
      have hsplit_sum : ∀ (g : Fin (n + 1) → ℝ),
          ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ k ≤ j.val), g j =
            g (Fin.last n) +
              ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val), g j.castSucc := by
        intro g
        rw [Fin.sum_univ_castSucc_filter_ge hk_le]
        ring
      have hsplit_coord : ∀ (y : ℝ) (x' : Fin n → ℝ),
          ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ k ≤ j.val),
              c j * (e.symm (y, x') j) =
            c (Fin.last n) * y +
              ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val),
                c j.castSucc * x' j := by
        intro y x'
        rw [hsplit_sum, he_last]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by rw [he_cast]
      have hmeas_lhs : Measurable (fun x : Fin (n + 1) → ℝ ↦
          f x * ENNReal.ofReal (Real.exp (θ *
            ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ k ≤ j.val), c j * x j))) :=
        hf_meas.mul (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
            measurable_const.mul (measurable_pi_apply j)))))
      have hLHS :
          ∫⁻ x, f x * ENNReal.ofReal (Real.exp (θ *
                ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ k ≤ j.val), c j * x j))
              ∂(Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 1) =
            ∫⁻ p : ℝ × (Fin n → ℝ), f (e.symm p) * ENNReal.ofReal (Real.exp (θ *
                ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ k ≤ j.val),
                  c j * e.symm p j)) ∂((gaussianReal 0 1).prod μn) :=
        (hmp.symm.lintegral_comp hmeas_lhs).symm
      have hRHS_f :
          ∫⁻ x, f x ∂(Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 1) =
            ∫⁻ x', f' x' ∂μn := by
        have hcomp : ∫⁻ x, f x ∂(Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 1) =
            ∫⁻ p : ℝ × (Fin n → ℝ), f (e.symm p) ∂((gaussianReal 0 1).prod μn) :=
          (hmp.symm.lintegral_comp hf_meas).symm
        rw [hcomp, lintegral_prod (fun p ↦ f (e.symm p))
          (hf_meas.comp e.symm.measurable).aemeasurable]
        simp_rw [hf'_eq]
        rw [lintegral_const, measure_univ, mul_one]
      rw [hLHS, hRHS_f]
      have hmeas_prod : Measurable (fun p : ℝ × (Fin n → ℝ) ↦
          f (e.symm p) * ENNReal.ofReal (Real.exp (θ *
            ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ k ≤ j.val),
              c j * e.symm p j))) :=
        hmeas_lhs.comp e.symm.measurable
      rw [lintegral_prod _ hmeas_prod.aemeasurable]
      have hmeas_in : Measurable (fun x' : Fin n → ℝ ↦
          f' x' * ENNReal.ofReal (Real.exp (θ *
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val), c j.castSucc * x' j))) :=
        hf'_meas.mul (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
            measurable_const.mul (measurable_pi_apply j)))))
      have hinner : ∀ y : ℝ,
          ∫⁻ x', f (e.symm (y, x')) * ENNReal.ofReal (Real.exp (θ *
              ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ k ≤ j.val),
                c j * e.symm (y, x') j)) ∂μn =
            ENNReal.ofReal (Real.exp ((θ * c (Fin.last n)) * y)) *
              ((∫⁻ x', f' x' ∂μn) * ENNReal.ofReal (Real.exp (θ ^ 2 / 2 *
                ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val),
                  (c j.castSucc) ^ 2))) := by
        intro y
        have hrew : ∀ x' : Fin n → ℝ,
            f (e.symm (y, x')) * ENNReal.ofReal (Real.exp (θ *
                ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ k ≤ j.val),
                  c j * e.symm (y, x') j)) =
              ENNReal.ofReal (Real.exp ((θ * c (Fin.last n)) * y)) *
                (f' x' * ENNReal.ofReal (Real.exp (θ *
                  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val),
                    c j.castSucc * x' j))) := by
          intro x'
          rw [hf'_eq y x', hsplit_coord y x', mul_add, Real.exp_add,
            ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
          ac_rfl
        simp_rw [hrew]
        rw [lintegral_const_mul _ hmeas_in]
        congr 1
        exact ih k hk_le (fun j ↦ c j.castSucc) θ f' hf'_meas hf'_pref
      simp_rw [hinner]
      have hmeas_out : Measurable (fun y : ℝ ↦
          ENNReal.ofReal (Real.exp ((θ * c (Fin.last n)) * y))) :=
        ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
      rw [lintegral_mul_const _ hmeas_out, lintegral_gaussianReal_exp_mul (θ * c (Fin.last n)),
        hsplit_sum (fun j ↦ (c j) ^ 2), mul_add, Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_pos _).le]
      have hsq : (θ * c (Fin.last n)) ^ 2 / 2 = θ ^ 2 / 2 * (c (Fin.last n)) ^ 2 := by ring
      rw [hsq]
      ac_rfl
where
  Fin.sum_univ_castSucc_filter_ge {n k : ℕ} (hk : k ≤ n) (g : Fin (n + 1) → ℝ) :
      ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ k ≤ j.val), g j =
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val), g j.castSucc) +
          g (Fin.last n) := by
    rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, hk, ite_true]

/-- **Discrete exponential Doob maximal inequality** (one-sided) for weighted i.i.d. standard
Gaussians: for `λ ≥ 0` and `V = ∑ (c j)^2 > 0`,
`P(∃ k ≤ n, λ ≤ ∑_{j < k} c j * X j) ≤ exp (-λ^2 / (2 V))`. -/
theorem prob_max_partial_sum_gaussian_ge_le {n : ℕ} (c : Fin n → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hV : 0 < ∑ j : Fin n, (c j) ^ 2) :
    (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).real
        {x | ∃ k ≤ n, lam ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), c j * x j} ≤
      Real.exp (-(lam ^ 2) / (2 * ∑ j : Fin n, (c j) ^ 2)) := by
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  let V : ℝ := ∑ j : Fin n, (c j) ^ 2
  let S : ℕ → (Fin n → ℝ) → ℝ := fun k x ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), c j * x j
  have hS_meas : ∀ k, Measurable (S k) := fun k ↦
    Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
  let A : ℕ → Set (Fin n → ℝ) := fun k ↦ {x | (∀ m < k, S m x < lam) ∧ lam ≤ S k x}
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦ by
    have h1 : MeasurableSet {x | ∀ m < k, S m x < lam} := by
      have : {x | ∀ m < k, S m x < lam} = ⋂ m : ℕ, ⋂ (_ : m < k), {x | S m x < lam} := by
        ext x; simp
      rw [this]
      exact MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_lt (hS_meas m) measurable_const
    exact h1.inter (measurableSet_le measurable_const (hS_meas k))
  have hA_disj : Pairwise (Function.onFun Disjoint A) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact not_lt_of_ge h1.2 (h2.1 k₁ hlt)
    · exact not_lt_of_ge h2.2 (h1.1 k₂ hgt)
  have hunion : {x | ∃ k ≤ n, lam ≤ S k x} = ⋃ k ∈ Finset.range (n + 1), A k := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff]
    constructor
    · intro h
      let k := Nat.find h
      have hk : k ≤ n ∧ lam ≤ S k x := Nat.find_spec h
      refine ⟨k, hk.1, fun m hm ↦ ?_, hk.2⟩
      by_contra hge
      push Not at hge
      exact Nat.find_min h hm ⟨le_trans hm.le hk.1, hge⟩
    · rintro ⟨k, hk, _, hSk⟩; exact ⟨k, hk, hSk⟩
  let θ : ℝ := lam / V
  have hθ_nn : 0 ≤ θ := div_nonneg hlam hV.le
  have hstep : ∀ k ∈ Finset.range (n + 1),
      ENNReal.ofReal (Real.exp (θ * lam)) * μ (A k) ≤
        ∫⁻ x in A k, ENNReal.ofReal (Real.exp (θ * S n x)) ∂μ := by
    intro k hk
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    let f : (Fin n → ℝ) → ℝ≥0∞ :=
      Set.indicator (A k) (fun x ↦ ENNReal.ofReal (Real.exp (θ * S k x)))
    have hf_meas : Measurable f :=
      (ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul (hS_meas k)))).indicator
        (hA_meas k)
    have hf_pref : ∀ x y : Fin n → ℝ, (∀ j : Fin n, j.val < k → x j = y j) → f x = f y := by
      intro x y hxy
      have hSm : ∀ m ≤ k, S m x = S m y := fun m hm ↦
        Finset.sum_congr rfl fun j hj ↦ by
          rw [hxy j (lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hm)]
      have hmem : x ∈ A k ↔ y ∈ A k := by
        simp only [A, Set.mem_ofPred_eq]
        constructor <;> rintro ⟨h1, h2⟩
        · exact ⟨fun m hm ↦ by rw [← hSm m hm.le]; exact h1 m hm,
            by rw [← hSm k le_rfl]; exact h2⟩
        · exact ⟨fun m hm ↦ by rw [hSm m hm.le]; exact h1 m hm,
            by rw [hSm k le_rfl]; exact h2⟩
      by_cases hx : x ∈ A k
      · dsimp only [f]
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mp hx), hSm k le_rfl]
      · dsimp only [f]
        rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem.mpr hx)]
    have hfac := lintegral_prefix_mul_exp_suffix k hk_le c θ f hf_meas hf_pref
    have hge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (θ ^ 2 / 2 *
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val), (c j) ^ 2)) := by
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hlow : ENNReal.ofReal (Real.exp (θ * lam)) * μ (A k) ≤ ∫⁻ x, f x ∂μ := by
      calc ENNReal.ofReal (Real.exp (θ * lam)) * μ (A k)
          = ∫⁻ _ in A k, ENNReal.ofReal (Real.exp (θ * lam)) ∂μ :=
            (setLIntegral_const (A k) _).symm
        _ ≤ ∫⁻ x in A k, ENNReal.ofReal (Real.exp (θ * S k x)) ∂μ := by
            refine setLIntegral_mono' (hA_meas k) fun x hx ↦ ?_
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left hx.2 hθ_nn))
        _ = ∫⁻ x, f x ∂μ := (lintegral_indicator (hA_meas k) _).symm
    have hprod_eq : ∀ x : Fin n → ℝ,
        f x * ENNReal.ofReal (Real.exp (θ *
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val), c j * x j)) =
          Set.indicator (A k) (fun x ↦ ENNReal.ofReal (Real.exp (θ * S n x))) x := by
      intro x
      by_cases hx : x ∈ A k
      · simp only [f, Set.indicator_of_mem hx]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← mul_add]
        have hsum_split : S k x +
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val), c j * x j = S n x := by
          dsimp only [S]
          have hSn : Finset.univ.filter (fun j : Fin n ↦ j.val < n) = Finset.univ := by
            ext j; simp
          rw [hSn]
          have hcompl : Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val) =
              Finset.univ.filter (fun j : Fin n ↦ ¬ j.val < k) := by
            ext j; simp [not_lt]
          rw [hcompl, Finset.sum_filter_add_sum_filter_not]
        rw [hsum_split]
      · simp only [f, Set.indicator_of_notMem hx, zero_mul]
    calc ENNReal.ofReal (Real.exp (θ * lam)) * μ (A k)
        ≤ (∫⁻ x, f x ∂μ) * 1 := by rw [mul_one]; exact hlow
      _ ≤ (∫⁻ x, f x ∂μ) * ENNReal.ofReal (Real.exp (θ ^ 2 / 2 *
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val), (c j) ^ 2)) :=
          mul_le_mul_of_nonneg_left hge1 zero_le
      _ = ∫⁻ x, f x * ENNReal.ofReal (Real.exp (θ *
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val), c j * x j)) ∂μ := hfac.symm
      _ = ∫⁻ x in A k, ENNReal.ofReal (Real.exp (θ * S n x)) ∂μ := by
          simp_rw [hprod_eq]; exact lintegral_indicator (hA_meas k) _
  have htot_exp : ∫⁻ x, ENNReal.ofReal (Real.exp (θ * S n x)) ∂μ =
      ENNReal.ofReal (Real.exp (θ ^ 2 / 2 * V)) := by
    have h0 := lintegral_prefix_mul_exp_suffix (n := n) 0 (Nat.zero_le n) c θ (fun _ ↦ 1)
      measurable_const (fun _ _ _ ↦ rfl)
    have hfilt0 : Finset.univ.filter (fun j : Fin n ↦ 0 ≤ j.val) = Finset.univ := by
      ext j; simp
    have hfiltn : Finset.univ.filter (fun j : Fin n ↦ j.val < n) = Finset.univ := by
      ext j; simp
    simp only [hfilt0, one_mul, lintegral_const, measure_univ, mul_one] at h0
    simpa only [S, hfiltn, V] using h0
  have hmeas_E : ENNReal.ofReal (Real.exp (θ * lam)) * μ {x | ∃ k ≤ n, lam ≤ S k x} ≤
      ENNReal.ofReal (Real.exp (θ ^ 2 / 2 * V)) := by
    rw [hunion, measure_biUnion_finset (fun i _ j _ hij ↦ hA_disj hij) (fun k _ ↦ hA_meas k),
      Finset.mul_sum]
    calc ∑ k ∈ Finset.range (n + 1), ENNReal.ofReal (Real.exp (θ * lam)) * μ (A k)
        ≤ ∑ k ∈ Finset.range (n + 1), ∫⁻ x in A k, ENNReal.ofReal (Real.exp (θ * S n x)) ∂μ :=
          Finset.sum_le_sum hstep
      _ = ∫⁻ x in ⋃ k ∈ Finset.range (n + 1), A k,
            ENNReal.ofReal (Real.exp (θ * S n x)) ∂μ :=
          (lintegral_biUnion_finset (fun i _ j _ hij ↦ hA_disj hij)
            (fun k _ ↦ hA_meas k) _).symm
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (θ * S n x)) ∂μ := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (Real.exp (θ ^ 2 / 2 * V)) := htot_exp
  have hreal : Real.exp (θ * lam) * μ.real {x | ∃ k ≤ n, lam ≤ S k x} ≤
      Real.exp (θ ^ 2 / 2 * V) := by
    have hfin : μ {x | ∃ k ≤ n, lam ≤ S k x} ≠ ⊤ := measure_ne_top μ _
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_E
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal (Real.exp_pos _).le] at h1
    exact h1
  have hdiv : μ.real {x | ∃ k ≤ n, lam ≤ S k x} ≤
      Real.exp (θ ^ 2 / 2 * V) / Real.exp (θ * lam) := by
    rw [le_div_iff₀ (Real.exp_pos _), mul_comm]; exact hreal
  refine hdiv.trans_eq ?_
  rw [← Real.exp_sub]
  congr 1
  dsimp only [θ, V]
  field_simp [hV.ne']
  ring

/-- Two-sided discrete exponential Doob maximal inequality for weighted i.i.d.
standard Gaussians. -/
theorem prob_max_abs_partial_sum_gaussian_ge_le {n : ℕ} (c : Fin n → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hV : 0 < ∑ j : Fin n, (c j) ^ 2) :
    (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).real
        {x | ∃ k ≤ n, lam ≤ |∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), c j * x j|} ≤
      2 * Real.exp (-(lam ^ 2) / (2 * ∑ j : Fin n, (c j) ^ 2)) := by
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  let Epos : Set (Fin n → ℝ) :=
    {x | ∃ k ≤ n, lam ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), c j * x j}
  let Eneg : Set (Fin n → ℝ) :=
    {x | ∃ k ≤ n, lam ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), (-c j) * x j}
  have hsub : {x | ∃ k ≤ n,
      lam ≤ |∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), c j * x j|} ⊆ Epos ∪ Eneg := by
    rintro x ⟨k, hk, h⟩
    rcases le_abs.mp h with h1 | h2
    · exact Or.inl ⟨k, hk, h1⟩
    · refine Or.inr ⟨k, hk, ?_⟩
      simpa only [neg_mul, Finset.sum_neg_distrib] using h2
  have hVneg : ∑ j : Fin n, (-c j) ^ 2 = ∑ j : Fin n, (c j) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ neg_sq _
  have h1 := prob_max_partial_sum_gaussian_ge_le c hlam hV
  have h2 := prob_max_partial_sum_gaussian_ge_le (fun j ↦ -c j) hlam (hVneg.symm ▸ hV)
  rw [hVneg] at h2
  calc μ.real {x | ∃ k ≤ n,
          lam ≤ |∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), c j * x j|}
      ≤ μ.real (Epos ∪ Eneg) := measureReal_mono hsub
    _ ≤ μ.real Epos + μ.real Eneg := measureReal_union_le Epos Eneg
    _ ≤ Real.exp (-(lam ^ 2) / (2 * ∑ j : Fin n, (c j) ^ 2)) +
          Real.exp (-(lam ^ 2) / (2 * ∑ j : Fin n, (c j) ^ 2)) := add_le_add h1 h2
    _ = 2 * Real.exp (-(lam ^ 2) / (2 * ∑ j : Fin n, (c j) ^ 2)) := by ring

/-- Pushing `dysonChainMeasure N K` forward to a window of `L` steps and a single matrix entry
`p : Fin N × Fin N` yields `Measure.pi (fun _ : Fin L ↦ gaussianReal 0 1)`. -/
theorem measurePreserving_dysonChainMeasure_window_coord {N K k₀ L : ℕ} (hkL : k₀ + L ≤ K)
    (p : Fin N × Fin N) :
    MeasurePreserving
      (fun g : Fin K → Fin N × Fin N → ℝ ↦
        fun j : Fin L ↦ g ⟨k₀ + j.val, by omega⟩ p)
      (dysonChainMeasure N K)
      (Measure.pi fun _ : Fin L ↦ gaussianReal 0 1) := by
  let proj : (Fin K → Fin N × Fin N → ℝ) → (Fin L → ℝ) :=
    fun g j ↦ g ⟨k₀ + j.val, by omega⟩ p
  have hmeas : Measurable proj := measurable_pi_iff.mpr fun j ↦
    (measurable_pi_apply p).comp (measurable_pi_apply (⟨k₀ + j.val, by omega⟩ : Fin K))
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let t : Fin K → Set (Fin N × Fin N → ℝ) := fun r ↦
    if h : k₀ ≤ r.val ∧ r.val < k₀ + L then
      (fun M : Fin N × Fin N → ℝ ↦ M p) ⁻¹' s ⟨r.val - k₀, by omega⟩
    else Set.univ
  have hpre : proj ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext g
    simp only [Set.mem_preimage, Set.mem_univ_pi, proj, t]
    constructor
    · intro hg r
      split_ifs with hr
      · have heq : (⟨k₀ + (r.val - k₀), by omega⟩ : Fin K) = r := by
          ext; change k₀ + (r.val - k₀) = r.val; omega
        simpa only [Set.mem_preimage, heq] using hg ⟨r.val - k₀, by omega⟩
      · trivial
    · intro hg j
      have hr := hg ⟨k₀ + j.val, by omega⟩
      have hcond : k₀ ≤ k₀ + j.val ∧ k₀ + j.val < k₀ + L := ⟨Nat.le_add_right _ _, by omega⟩
      simp only [hcond, and_self, dite_true, Set.mem_preimage] at hr
      have heq : (⟨k₀ + j.val - k₀, by omega⟩ : Fin L) = j := by
        ext; change k₀ + j.val - k₀ = j.val; omega
      rwa [heq] at hr
  rw [hpre, dysonChainMeasure_def, Measure.pi_pi]
  have hsingle : ∀ (A : Set ℝ), MeasurableSet A →
      gaussianMatrixMeasure N ((fun M : Fin N × Fin N → ℝ ↦ M p) ⁻¹' A) =
        gaussianReal 0 1 A := fun A hA ↦ by
    rw [gaussianMatrixMeasure_def]
    exact (measurePreserving_eval (fun _ : Fin N × Fin N ↦ gaussianReal 0 1) p).measure_preimage
      hA.nullMeasurableSet
  have hprod_t : ∏ r : Fin K, gaussianMatrixMeasure N (t r) =
      ∏ j : Fin L, gaussianReal 0 1 (s j) := by
    let emb : Fin L ↪ Fin K := ⟨fun j ↦ ⟨k₀ + j.val, by omega⟩, fun a b hab ↦ by
      ext; have := congrArg Fin.val hab; dsimp at this; omega⟩
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map emb))]
    · rw [Finset.prod_map]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hcond : k₀ ≤ (emb j).val ∧ (emb j).val < k₀ + L := by
        change k₀ ≤ k₀ + j.val ∧ k₀ + j.val < k₀ + L; omega
      simp only [t, hcond, and_self, dite_true]
      have heq : (⟨(emb j).val - k₀, by omega⟩ : Fin L) = j := by
        ext; change k₀ + j.val - k₀ = j.val; omega
      rw [heq]
      exact hsingle (s j) (hs j)
    · intro r _ hr
      have hnot : ¬ (k₀ ≤ r.val ∧ r.val < k₀ + L) := by
        intro hcond
        apply hr
        rw [Finset.mem_map]
        exact ⟨⟨r.val - k₀, by omega⟩, Finset.mem_univ _, by
          ext; change k₀ + (r.val - k₀) = r.val; omega⟩
      simp only [t, hnot, dite_false, measure_univ]
  exact hprod_t

/-- Two-sided exponential Doob maximal inequality for a single coordinate `p` on any step window
`[k₀, k₀ + L]` under `dysonChainMeasure N K`. -/
theorem prob_max_coord_sum_dysonChainMeasure_ge_le {N K k₀ L : ℕ} (hkL : k₀ + L ≤ K)
    (p : Fin N × Fin N) (c : Fin L → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hV : 0 < ∑ j : Fin L, (c j) ^ 2) :
    (dysonChainMeasure N K).real
        {g | ∃ m ≤ L,
          lam ≤ |∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.val < m),
            c j * g ⟨k₀ + j.val, by omega⟩ p|} ≤
      2 * Real.exp (-(lam ^ 2) / (2 * ∑ j : Fin L, (c j) ^ 2)) := by
  have hmp := measurePreserving_dysonChainMeasure_window_coord hkL p
  let E : Set (Fin L → ℝ) :=
    {x | ∃ m ≤ L, lam ≤ |∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.val < m), c j * x j|}
  have hE_meas : MeasurableSet E := by
    have heq : E = ⋃ m ∈ Finset.range (L + 1),
        {x : Fin L → ℝ |
          lam ≤ |∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.val < m), c j * x j|} := by
      ext x; simp [E]
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun m _ ↦ measurableSet_le measurable_const ?_
    exact continuous_abs.measurable.comp
      (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j))
  have hpre : {g : Fin K → Fin N × Fin N → ℝ | ∃ m ≤ L,
      lam ≤ |∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.val < m),
        c j * g ⟨k₀ + j.val, by omega⟩ p|} =
      (fun g (j : Fin L) ↦ g ⟨k₀ + j.val, by omega⟩ p) ⁻¹' E := rfl
  rw [hpre, Measure.real, hmp.measure_preimage hE_meas.nullMeasurableSet]
  exact prob_max_abs_partial_sum_gaussian_ge_le c hlam hV

end GaussianDoobMaximal

/-! ### Section 2: Matrix OU chain window oscillation bound -/

section MatrixOUWindowOsc

open scoped Matrix.Norms.L2Operator

/-- Closed-form expansion of `matrixOUChain δ g A₀ (k₀ + m)` in terms of the state at step `k₀`
and the `m` subsequent `GUE(N)` noise increments. -/
theorem matrixOUChain_add_eq {N : ℕ} (δ : ℝ) (g : ℕ → Fin N × Fin N → ℝ)
    (A₀ : Matrix (Fin N) (Fin N) ℂ) (k₀ m : ℕ) :
    matrixOUChain δ g A₀ (k₀ + m) =
      ((Real.sqrt (1 - δ) ^ m : ℝ) : ℂ) • matrixOUChain δ g A₀ k₀ +
        ((Real.sqrt δ : ℝ) : ℂ) •
          ∑ j ∈ Finset.range m,
            ((Real.sqrt (1 - δ) ^ (m - 1 - j) : ℝ) : ℂ) • gaussianEnsemble 2 N (g (k₀ + j)) := by
  induction m with
  | zero =>
    simp only [pow_zero, Complex.ofReal_one, one_smul, Finset.range_zero,
      Finset.sum_empty, smul_zero, add_zero]
  | succ m ih =>
    rw [← Nat.add_assoc, matrixOUChain_succ, ih]
    ext a b
    simp only [matrixOUMix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      Complex.ofReal_one, one_mul]
    have hsum : ∑ j ∈ Finset.range m,
        ((Real.sqrt (1 - δ) : ℝ) : ℂ) * (((Real.sqrt δ : ℝ) : ℂ) *
          (((Real.sqrt (1 - δ) ^ (m - 1 - j) : ℝ) : ℂ) *
            gaussianEnsemble 2 N (g (k₀ + j)) a b)) =
        ∑ j ∈ Finset.range m, ((Real.sqrt δ : ℝ) : ℂ) *
          (((Real.sqrt (1 - δ) ^ (m - j) : ℝ) : ℂ) *
            gaussianEnsemble 2 N (g (k₀ + j)) a b) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < m := Finset.mem_range.mp hj
      have hexp : m - j = (m - 1 - j) + 1 := by omega
      rw [hexp, pow_succ', Complex.ofReal_mul]; ring
    have hpow : ((Real.sqrt (1 - δ) : ℝ) : ℂ) * ((Real.sqrt (1 - δ) ^ m : ℝ) : ℂ) =
        ((Real.sqrt (1 - δ) ^ (m + 1) : ℝ) : ℂ) := by
      rw [pow_succ', Complex.ofReal_mul]
    rw [mul_add, ← mul_assoc, hpow, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, hsum]
    ring

/-- Linear combination of `gueMat` matrices equals `gueMat` of the entrywise linear combination. -/
private lemma sum_smul_gueMat {N : ℕ} {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (G : ι → Fin N × Fin N → ℝ) :
    ∑ j ∈ s, ((w j : ℝ) : ℂ) • gueMat (G j) =
      gueMat (fun p ↦ ∑ j ∈ s, w j * G j p) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, gueMat_apply]
  split_ifs with h1 h2
  · subst h1; push_cast; rfl
  · rw [Complex.ext_iff]
    simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, zero_add,
      Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, one_mul]
    constructor <;> rw [Finset.sum_div] <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [Complex.ext_iff]
    simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, zero_add, zero_sub,
      Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, mul_zero, one_mul]
    constructor
    · rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [Finset.sum_div, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Bernoulli inequality `1 - n * x ≤ (1 - x) ^ n` for `x ≤ 1`. -/
private lemma one_sub_mul_le_pow_real {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h1 : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : 0 ≤ (k : ℝ) * x ^ 2 := by positivity
    push_cast; nlinarith

/-- **Window oscillation bound for the stochastic noise part of `matrixOUChain`**:
if `0 < δ`, `L ≥ 1`, `k₀ + L ≤ K`, and `L * δ ≤ 1 / 2`, then for every `R > 0`,
the probability under `dysonChainMeasure N K` that the noise contribution over steps
`0 ≤ m ≤ L` starting at `k₀` ever exceeds operator norm `R` is at most
`2 * N^2 * exp (-R^2 / (4 * N * L * δ))`. -/
theorem prob_matrixOUChain_noise_window_gt_le {N K k₀ L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    (hkL : k₀ + L ≤ K) {δ R : ℝ} (hδ : 0 < δ) (hLδ : (L : ℝ) * δ ≤ 1 / 2) (hR : 0 < R) :
    (dysonChainMeasure N K).real
        {g | ∃ m ≤ L,
          R < ‖((Real.sqrt δ : ℝ) : ℂ) •
            ∑ j ∈ Finset.range m,
              ((Real.sqrt (1 - δ) ^ (m - 1 - j) : ℝ) : ℂ) •
                gaussianEnsemble 2 N (extendNoise g (k₀ + j))‖} ≤
      2 * (N : ℝ) ^ 2 * Real.exp (-(R ^ 2) / (4 * (N : ℝ) * (L : ℝ) * δ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hδ_le : δ ≤ 1 / 2 := by
    have h1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  have h1d_pos : 0 < 1 - δ := by linarith
  have hρ_pos : 0 < Real.sqrt (1 - δ) := Real.sqrt_pos.mpr h1d_pos
  have hρ_le1 : Real.sqrt (1 - δ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  let c : Fin L → ℝ := fun j ↦ (Real.sqrt (1 - δ)⁻¹) ^ j.val
  have hpow_ge : (1 / 2 : ℝ) ≤ (1 - δ) ^ L := by
    have hbern := one_sub_mul_le_pow_real (by linarith : δ ≤ 1) L
    linarith
  have hV_pos : 0 < ∑ j : Fin L, (c j) ^ 2 := by
    have h0 : (0 : ℝ) < (c ⟨0, by omega⟩) ^ 2 := by simp [c]
    exact lt_of_lt_of_le h0
      (Finset.single_le_sum (f := fun j : Fin L ↦ (c j) ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ _))
  have hV_le : ∑ j : Fin L, (c j) ^ 2 ≤ 2 * (L : ℝ) := by
    have hterm : ∀ j : Fin L, (c j) ^ 2 ≤ 2 := fun j ↦ by
      have hsq : (c j) ^ 2 = ((1 - δ)⁻¹) ^ j.val := by
        dsimp only [c]
        rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (inv_nonneg.mpr h1d_pos.le)]
      rw [hsq, inv_pow]
      have hge : (1 / 2 : ℝ) ≤ (1 - δ) ^ j.val :=
        hpow_ge.trans (pow_le_pow_of_le_one h1d_pos.le (by linarith) j.isLt.le)
      rw [inv_le_comm₀ (pow_pos h1d_pos _) (by norm_num)]
      linarith
    calc ∑ j : Fin L, (c j) ^ 2 ≤ ∑ _j : Fin L, (2 : ℝ) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = 2 * (L : ℝ) := by simp [mul_comm]
  let lam : ℝ := R / Real.sqrt ((N : ℝ) * δ)
  have hlam_pos : 0 < lam := div_pos hR (Real.sqrt_pos.mpr (mul_pos hN_pos hδ))
  let badP : Fin N × Fin N → Set (Fin K → Fin N × Fin N → ℝ) := fun p ↦
    {g | ∃ m ≤ L,
      lam ≤ |∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.val < m),
        c j * g ⟨k₀ + j.val, by omega⟩ p|}
  have hsub : {g : Fin K → Fin N × Fin N → ℝ | ∃ m ≤ L,
        R < ‖((Real.sqrt δ : ℝ) : ℂ) •
          ∑ j ∈ Finset.range m,
            ((Real.sqrt (1 - δ) ^ (m - 1 - j) : ℝ) : ℂ) •
              gaussianEnsemble 2 N (extendNoise g (k₀ + j))‖} ⊆
      ⋃ p : Fin N × Fin N, badP p := by
    intro g hg
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists, badP, Set.mem_ofPred_eq, not_and, not_le] at hnot
    rcases hg with ⟨m, hmL, hgt⟩
    let W : Matrix (Fin N) (Fin N) ℂ :=
      ((Real.sqrt δ : ℝ) : ℂ) • ∑ j ∈ Finset.range m,
        ((Real.sqrt (1 - δ) ^ (m - 1 - j) : ℝ) : ℂ) •
          gaussianEnsemble 2 N (extendNoise g (k₀ + j))
    have hW_eq : W = ((Real.sqrt (δ / (N : ℝ)) : ℝ) : ℂ) •
        gueMat (fun p ↦ ∑ j ∈ Finset.range m,
          Real.sqrt (1 - δ) ^ (m - 1 - j) * extendNoise g (k₀ + j) p) := by
      dsimp only [W]
      have hgue : ∀ j ∈ Finset.range m,
          ((Real.sqrt (1 - δ) ^ (m - 1 - j) : ℝ) : ℂ) •
            gaussianEnsemble 2 N (extendNoise g (k₀ + j)) =
          (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) •
            (((Real.sqrt (1 - δ) ^ (m - 1 - j) : ℝ) : ℂ) •
              gueMat (extendNoise g (k₀ + j))) := fun j _ ↦ by
        rw [gaussianEnsemble_two_eq_smul_gueMat, smul_comm]
      rw [Finset.sum_congr rfl hgue, ← Finset.smul_sum, sum_smul_gueMat, smul_smul]
      congr 1
      rw [← Complex.ofReal_mul, Real.sqrt_div hδ.le, div_eq_mul_inv]
    have hW_frob : beyFrobSq W = (δ / (N : ℝ)) *
        ∑ p : Fin N × Fin N,
          (∑ j ∈ Finset.range m,
            Real.sqrt (1 - δ) ^ (m - 1 - j) * extendNoise g (k₀ + j) p) ^ 2 := by
      rw [hW_eq]
      have hsc : ∀ (α : ℝ) (M : Matrix (Fin N) (Fin N) ℂ),
          beyFrobSq (((α : ℝ) : ℂ) • M) = α ^ 2 * beyFrobSq M := fun α M ↦ by
        simp only [frobNormSq_def, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]
      rw [hsc, Real.sq_sqrt (div_nonneg hδ.le hN_pos.le), frobNormSq_gueMat]
    have hcoord_bd : ∀ p : Fin N × Fin N,
        |∑ j ∈ Finset.range m,
          Real.sqrt (1 - δ) ^ (m - 1 - j) * extendNoise g (k₀ + j) p| ≤ lam := by
      intro p
      by_cases hm0 : m = 0
      · subst hm0; simp [hlam_pos.le]
      · have hrew : ∑ j ∈ Finset.range m,
            Real.sqrt (1 - δ) ^ (m - 1 - j) * extendNoise g (k₀ + j) p =
          Real.sqrt (1 - δ) ^ (m - 1) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.val < m),
              c j * g ⟨k₀ + j.val, by omega⟩ p := by
          rw [Finset.mul_sum]
          refine (Finset.sum_bij (fun (j : ℕ) (hj : j ∈ Finset.range m) ↦
              (⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hmL⟩ : Fin L)) ?_ ?_ ?_ ?_)
          · intro j hj; simp [Finset.mem_range.mp hj]
          · intro a _ b _ hab; exact congrArg Fin.val hab
          · intro j hj
            exact ⟨j.val, Finset.mem_range.mpr (Finset.mem_filter.mp hj).2, rfl⟩
          · intro j hj
            have hjm : j < m := Finset.mem_range.mp hj
            have hjk : k₀ + j < K := by omega
            simp only [extendNoise_of_lt _ hjk, c]
            rw [← mul_assoc]
            congr 1
            have hinv : Real.sqrt (1 - δ)⁻¹ = (Real.sqrt (1 - δ))⁻¹ := Real.sqrt_inv _
            rw [hinv, inv_pow, ← div_eq_mul_inv]
            have hexp : m - 1 = (m - 1 - j) + j := by omega
            conv_rhs => rw [hexp, pow_add]
            rw [mul_div_cancel_right₀ _ (pow_ne_zero j hρ_pos.ne')]
        rw [hrew, abs_mul, abs_of_nonneg (pow_nonneg hρ_pos.le _)]
        calc Real.sqrt (1 - δ) ^ (m - 1) *
              |∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.val < m),
                c j * g ⟨k₀ + j.val, by omega⟩ p|
            ≤ 1 * lam := mul_le_mul (pow_le_one₀ hρ_pos.le hρ_le1) (hnot p m hmL).le
              (abs_nonneg _) zero_le_one
          _ = lam := one_mul _
    have hfrob_le : beyFrobSq W ≤ R ^ 2 := by
      rw [hW_frob]
      have hsum_le : ∑ p : Fin N × Fin N,
          (∑ j ∈ Finset.range m,
            Real.sqrt (1 - δ) ^ (m - 1 - j) * extendNoise g (k₀ + j) p) ^ 2 ≤
          ((N : ℝ) ^ 2) * lam ^ 2 := by
        calc ∑ p : Fin N × Fin N,
              (∑ j ∈ Finset.range m,
                Real.sqrt (1 - δ) ^ (m - 1 - j) * extendNoise g (k₀ + j) p) ^ 2
            ≤ ∑ _p : Fin N × Fin N, lam ^ 2 := by
              refine Finset.sum_le_sum fun p _ ↦ ?_
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hcoord_bd p) 2
          _ = ((N : ℝ) ^ 2) * lam ^ 2 := by
              simp [Fintype.card_prod, sq]
      calc (δ / (N : ℝ)) * ∑ p : Fin N × Fin N,
              (∑ j ∈ Finset.range m,
                Real.sqrt (1 - δ) ^ (m - 1 - j) * extendNoise g (k₀ + j) p) ^ 2
          ≤ (δ / (N : ℝ)) * (((N : ℝ) ^ 2) * lam ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_le (div_nonneg hδ.le hN_pos.le)
        _ = R ^ 2 := by
            dsimp only [lam]
            rw [div_pow, Real.sq_sqrt (mul_nonneg hN_pos.le hδ.le)]
            field_simp [hN_pos.ne', hδ.ne']
    have hnorm_le : ‖W‖ ≤ R := by
      calc ‖W‖ ≤ Real.sqrt (beyFrobSq W) := norm_le_sqrt_frobNormSq W
        _ ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt hfrob_le
        _ = R := Real.sqrt_sq hR.le
    exact not_lt_of_ge hnorm_le hgt
  have hsingle : ∀ p : Fin N × Fin N,
      (dysonChainMeasure N K).real (badP p) ≤
        2 * Real.exp (-(R ^ 2) / (4 * (N : ℝ) * (L : ℝ) * δ)) := fun p ↦ by
    refine (prob_max_coord_sum_dysonChainMeasure_ge_le hkL p c hlam_pos.le hV_pos).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have h1 : lam ^ 2 / (2 * (2 * (L : ℝ))) ≤ lam ^ 2 / (2 * ∑ j : Fin L, (c j) ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left hV_le (by norm_num))
    have h2 : lam ^ 2 / (2 * (2 * (L : ℝ))) = R ^ 2 / (4 * (N : ℝ) * (L : ℝ) * δ) := by
      dsimp only [lam]
      rw [div_pow, Real.sq_sqrt (mul_nonneg hN_pos.le hδ.le)]
      field_simp [hN_pos.ne', hL_pos.ne', hδ.ne']; ring
    rw [neg_div, neg_div]
    linarith [h1, h2]
  calc (dysonChainMeasure N K).real
        {g | ∃ m ≤ L,
          R < ‖((Real.sqrt δ : ℝ) : ℂ) •
            ∑ j ∈ Finset.range m,
              ((Real.sqrt (1 - δ) ^ (m - 1 - j) : ℝ) : ℂ) •
                gaussianEnsemble 2 N (extendNoise g (k₀ + j))‖}
      ≤ (dysonChainMeasure N K).real (⋃ p : Fin N × Fin N, badP p) := measureReal_mono hsub
    _ ≤ ∑ p : Fin N × Fin N, (dysonChainMeasure N K).real (badP p) :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _p : Fin N × Fin N, 2 * Real.exp (-(R ^ 2) / (4 * (N : ℝ) * (L : ℝ) * δ)) :=
        Finset.sum_le_sum fun p _ ↦ hsingle p
    _ = 2 * (N : ℝ) ^ 2 * Real.exp (-(R ^ 2) / (4 * (N : ℝ) * (L : ℝ) * δ)) := by
        simp [Fintype.card_prod, sq]; ring

end MatrixOUWindowOsc

/-! ### Section 3: Uniform-in-`K` fine trajectory bulk rigidity -/

section FineTrajectoryRigidity

open scoped Matrix.Norms.L2Operator

/-- Elementary bound `|√(1 - δ)^m - 1| ≤ m * δ` for `0 ≤ δ ≤ 1`. -/
theorem one_sub_sqrt_pow_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (m : ℕ) :
    |Real.sqrt (1 - δ) ^ m - 1| ≤ (m : ℝ) * δ := by
  have h1d0 : 0 ≤ 1 - δ := by linarith
  have hρ_le : Real.sqrt (1 - δ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hpow_le : Real.sqrt (1 - δ) ^ m ≤ 1 := pow_le_one₀ (Real.sqrt_nonneg _) hρ_le
  rw [abs_of_nonpos (sub_nonpos.mpr hpow_le), neg_sub]
  have hsq_le : (1 - δ) ^ m ≤ Real.sqrt (1 - δ) ^ m := by
    refine pow_le_pow_left₀ h1d0 ?_ m
    have hsq := Real.sq_sqrt h1d0
    nlinarith [Real.sqrt_nonneg (1 - δ)]
  have hbern := one_sub_mul_le_pow_real hδ1 m
  linarith

private lemma eventually_rigidity_aux_bounds {ε D : ℝ} (hε : 0 < ε) :
    ∃ N₂ : ℕ, ∀ N : ℕ, N₂ ≤ N →
      (N : ℝ) ^ (-(ε / 2)) ≤ 1 / 2 ∧
      (Real.sqrt 2) ^ (N ^ 2) * Real.exp (-((N : ℝ) ^ 2)) ≤ (N : ℝ) ^ (-(D + 11)) ∧
      2 * (N : ℝ) ^ 2 * Real.exp (-((N : ℝ) ^ 4 / 64)) ≤ (N : ℝ) ^ (-(D + 11)) := by
  have htend_eps : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(ε / 2))) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (half_pos hε)).comp tendsto_natCast_atTop_atTop
  have hev_eps : ∀ᶠ N : ℕ in Filter.atTop, (N : ℝ) ^ (-(ε / 2)) ≤ 1 / 2 :=
    (htend_eps.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
  have htend_frob : Filter.Tendsto (fun N : ℕ ↦
      ((Real.sqrt 2) ^ (N ^ 2) * Real.exp (-((N : ℝ) ^ 2))) * (N : ℝ) ^ (D + 11))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun N : ℕ ↦
        Real.exp (-((1 / 2 : ℝ) * (N : ℝ) ^ 2)) * (N : ℝ) ^ (D + 11)) Filter.atTop (nhds 0) := by
      have hsub : Filter.Tendsto (fun x : ℝ ↦ x ^ (D + 11) * Real.exp (-(x / 2)))
          Filter.atTop (nhds 0) := by
        have hq := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (Nat.ceil (D + 11))
        have hsc : Filter.Tendsto (fun x : ℝ ↦ x / 2) Filter.atTop Filter.atTop :=
          Filter.Tendsto.atTop_div_const (by norm_num) tendsto_id
        have hlim : Filter.Tendsto (fun x : ℝ ↦ (2 : ℝ) ^ Nat.ceil (D + 11) *
            ((x / 2) ^ Nat.ceil (D + 11) * Real.exp (-(x / 2)))) Filter.atTop (nhds 0) := by
          simpa using (tendsto_const_nhds (x := (2 : ℝ) ^ Nat.ceil (D + 11))).mul (hq.comp hsc)
        refine squeeze_zero_norm' ?_ hlim
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
        rw [Real.norm_of_nonneg (by positivity)]
        have hle_pow : x ^ (D + 11) ≤ x ^ (Nat.ceil (D + 11)) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hx (Nat.le_ceil _)
        have heq : (2 : ℝ) ^ Nat.ceil (D + 11) *
            ((x / 2) ^ Nat.ceil (D + 11) * Real.exp (-(x / 2))) =
            x ^ Nat.ceil (D + 11) * Real.exp (-(x / 2)) := by
          rw [div_pow]; field_simp
        rw [heq]
        exact mul_le_mul_of_nonneg_right hle_pow (Real.exp_pos _).le
      refine squeeze_zero_norm' ?_ (hsub.comp tendsto_natCast_atTop_atTop)
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      rw [Real.norm_of_nonneg (by positivity), mul_comm]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      nlinarith
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [Filter.eventually_ge_atTop 1] with N _
    rw [Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hsq2 : (Real.sqrt 2) ^ (N ^ 2) = Real.exp ((N : ℝ) ^ 2 * (Real.log 2 / 2)) := by
      have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      rw [← Real.exp_log (pow_pos hpos _), Real.log_pow, Real.log_sqrt (by norm_num), Nat.cast_pow]
    rw [hsq2, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (N : ℝ)])
  have hev_frob : ∀ᶠ N : ℕ in Filter.atTop,
      (Real.sqrt 2) ^ (N ^ 2) * Real.exp (-((N : ℝ) ^ 2)) ≤ (N : ℝ) ^ (-(D + 11)) := by
    filter_upwards [htend_frob.eventually (gt_mem_nhds zero_lt_one),
      Filter.eventually_ge_atTop 1] with N hN hN1
    have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    rw [Real.rpow_neg hNp.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hNp _)]
    exact hN.le
  have htend_noise : Filter.Tendsto (fun N : ℕ ↦
      (2 * (N : ℝ) ^ 2 * Real.exp (-((N : ℝ) ^ 4 / 64))) * (N : ℝ) ^ (D + 11))
      Filter.atTop (nhds 0) := by
    have hq := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (Nat.ceil (D + 13))
    have hsc : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) / 64) Filter.atTop Filter.atTop :=
      (Filter.Tendsto.atTop_div_const (by norm_num) tendsto_id).comp tendsto_natCast_atTop_atTop
    have hlim : Filter.Tendsto (fun N : ℕ ↦
        2 * (64 : ℝ) ^ Nat.ceil (D + 13) * (((N : ℝ) / 64) ^ Nat.ceil (D + 13) *
          Real.exp (-((N : ℝ) / 64)))) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := 2 * (64 : ℝ) ^ Nat.ceil (D + 13))).mul (hq.comp hsc)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hNp : (0 : ℝ) < N := by linarith
    rw [Real.norm_of_nonneg (by positivity)]
    have hpow : (N : ℝ) ^ 2 * (N : ℝ) ^ (D + 11) ≤ (N : ℝ) ^ (Nat.ceil (D + 13)) := by
      rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hNp, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
      have := Nat.le_ceil (D + 13)
      push_cast; linarith
    have hexp : Real.exp (-((N : ℝ) ^ 4 / 64)) ≤ Real.exp (-((N : ℝ) / 64)) := by
      refine Real.exp_le_exp.mpr ?_
      have h2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (N : ℝ)]
    have hrhs : 2 * (64 : ℝ) ^ Nat.ceil (D + 13) * (((N : ℝ) / 64) ^ Nat.ceil (D + 13) *
        Real.exp (-((N : ℝ) / 64))) =
        2 * (N : ℝ) ^ Nat.ceil (D + 13) * Real.exp (-((N : ℝ) / 64)) := by
      rw [div_pow]; field_simp
    rw [hrhs]
    calc 2 * (N : ℝ) ^ 2 * Real.exp (-((N : ℝ) ^ 4 / 64)) * (N : ℝ) ^ (D + 11)
        = 2 * ((N : ℝ) ^ 2 * (N : ℝ) ^ (D + 11)) * Real.exp (-((N : ℝ) ^ 4 / 64)) := by ring
      _ ≤ 2 * (N : ℝ) ^ Nat.ceil (D + 13) * Real.exp (-((N : ℝ) / 64)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow (by norm_num)) hexp (Real.exp_pos _).le
            (by positivity)
  have hev_noise : ∀ᶠ N : ℕ in Filter.atTop,
      2 * (N : ℝ) ^ 2 * Real.exp (-((N : ℝ) ^ 4 / 64)) ≤ (N : ℝ) ^ (-(D + 11)) := by
    filter_upwards [htend_noise.eventually (gt_mem_nhds zero_lt_one),
      Filter.eventually_ge_atTop 1] with N hN hN1
    have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    rw [Real.rpow_neg hNp.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hNp _)]
    exact hN.le
  exact Filter.eventually_atTop.mp (hev_eps.and (hev_frob.and hev_noise))

/-- Measurability of `dysonChain` starting from a random initial GUE matrix on the product space. -/
theorem measurable_dysonChain_prod (N K : ℕ) (δ : ℝ) (k : ℕ) :
    Measurable (fun p : (Fin N × Fin N → ℝ) × (Fin K → Fin N × Fin N → ℝ) ↦
      dysonChain δ (extendNoise p.2)
        (eigAsc (gaussianEnsemble 2 N p.1) (isHermitian_gaussianEnsemble 2 N p.1)) k) := by
  induction k with
  | zero =>
    exact measurable_eigAsc_of_measurable
      ((measurable_gaussianEnsemble_two N).comp measurable_fst)
      (fun p ↦ isHermitian_gaussianEnsemble 2 N p.1)
  | succ r ih =>
    have hmat : Measurable (fun p : (Fin N × Fin N → ℝ) × (Fin K → Fin N × Fin N → ℝ) ↦
        matrixOUMix δ (diagReal (dysonChain δ (extendNoise p.2)
          (eigAsc (gaussianEnsemble 2 N p.1) (isHermitian_gaussianEnsemble 2 N p.1)) r))
          (extendNoise p.2 r)) := by
      rw [Matrix.measurable_iff]; intro i j
      simp only [matrixOUMix_apply, diagReal_apply]
      have h1 : Measurable (fun p : (Fin N × Fin N → ℝ) × (Fin K → Fin N × Fin N → ℝ) ↦
          if i = j then ((dysonChain δ (extendNoise p.2) (eigAsc (gaussianEnsemble 2 N p.1)
            (isHermitian_gaussianEnsemble 2 N p.1)) r i : ℝ) : ℂ) else 0) := by
        split_ifs
        · exact Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply i).comp ih)
        · exact measurable_const
      have h2 : Measurable (fun p : (Fin N × Fin N → ℝ) × (Fin K → Fin N × Fin N → ℝ) ↦
          gaussianEnsemble 2 N (extendNoise p.2 r) i j) := by
        by_cases hr : r < K
        · simp only [extendNoise_of_lt _ hr]
          exact (measurable_gaussianEnsemble_two_apply N i j).comp
            ((measurable_pi_apply (⟨r, hr⟩ : Fin K)).comp measurable_snd)
        · simp only [extendNoise_of_ge _ (not_lt.mp hr)]; exact measurable_const
      exact (measurable_const.mul h1).add (measurable_const.mul h2)
    exact measurable_eigAsc_of_measurable hmat
      (fun p ↦ isHermitian_matrixOUMix δ (isHermitian_diagReal _) _)

/-- Measurability of `matrixOUChain` starting from a random initial GUE matrix. -/
theorem measurable_matrixOUChain_prod (N K : ℕ) (δ : ℝ) (k : ℕ) :
    Measurable (fun p : (Fin N × Fin N → ℝ) × (Fin K → Fin N × Fin N → ℝ) ↦
      matrixOUChain δ (extendNoise p.2) (gaussianEnsemble 2 N p.1) k) := by
  induction k with
  | zero => exact (measurable_gaussianEnsemble_two N).comp measurable_fst
  | succ r ih =>
    rw [Matrix.measurable_iff]; intro i j
    simp only [matrixOUChain_succ, matrixOUMix_apply]
    have h1 := (Matrix.measurable_iff.mp ih) i j
    have h2 : Measurable (fun p : (Fin N × Fin N → ℝ) × (Fin K → Fin N × Fin N → ℝ) ↦
        gaussianEnsemble 2 N (extendNoise p.2 r) i j) := by
      by_cases hr : r < K
      · simp only [extendNoise_of_lt _ hr]
        exact (measurable_gaussianEnsemble_two_apply N i j).comp
          ((measurable_pi_apply (⟨r, hr⟩ : Fin K)).comp measurable_snd)
      · simp only [extendNoise_of_ge _ (not_lt.mp hr)]; exact measurable_const
    exact (measurable_const.mul h1).add (measurable_const.mul h2)

/-- Deterministic window-propagation step: if step `k₀` has bulk rigidity `≤ (1/2) N^(-1+ε)` and
Frobenius norm² `≤ 4 N`, and over `m` steps (`m * δ ≤ N^(-9)`) the noise norm is `≤ N^(-2) / 4`,
then step `k₀ + m` has bulk rigidity `≤ N^(-1+ε)`. -/
private lemma dyson_ou_window_rigidity_det {N : ℕ} (hN16 : 16 ≤ N) {ε δ : ℝ}
    (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    {g : ℕ → Fin N × Fin N → ℝ} {A₀ : Matrix (Fin N) (Fin N) ℂ} (hA₀ : A₀.IsHermitian)
    {k₀ m : ℕ} (hmδ : (m : ℝ) * δ ≤ (N : ℝ) ^ (-9 : ℝ))
    (a : Fin N)
    (hrig : |eigAsc (matrixOUChain δ g A₀ k₀) (isHermitian_matrixOUChain δ g hA₀ k₀) a -
      semicircleClassicalLocation N a.rev| ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (-1 + ε))
    (hfrob : beyFrobSq (matrixOUChain δ g A₀ k₀) ≤ 4 * (N : ℝ))
    (hnoise : ‖((Real.sqrt δ : ℝ) : ℂ) • ∑ j ∈ Finset.range m,
      ((Real.sqrt (1 - δ) ^ (m - 1 - j) : ℝ) : ℂ) • gaussianEnsemble 2 N (g (k₀ + j))‖ ≤
      (N : ℝ) ^ (-2 : ℝ) / 4) :
    |eigAsc (matrixOUChain δ g A₀ (k₀ + m)) (isHermitian_matrixOUChain δ g hA₀ (k₀ + m)) a -
      semicircleClassicalLocation N a.rev| ≤ (N : ℝ) ^ (-1 + ε) := by
  have hN_ge16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge16]
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by linarith only [hN_ge16]
  have hdiff_mat : matrixOUChain δ g A₀ (k₀ + m) - matrixOUChain δ g A₀ k₀ =
      ((Real.sqrt (1 - δ) ^ m - 1 : ℝ) : ℂ) • matrixOUChain δ g A₀ k₀ +
      ((Real.sqrt δ : ℝ) : ℂ) • ∑ j ∈ Finset.range m,
        ((Real.sqrt (1 - δ) ^ (m - 1 - j) : ℝ) : ℂ) • gaussianEnsemble 2 N (g (k₀ + j)) := by
    rw [matrixOUChain_add_eq]
    ext u v; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  have hnorm_k₀ : ‖matrixOUChain δ g A₀ k₀‖ ≤ 2 * Real.sqrt (N : ℝ) := by
    have hrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc ‖matrixOUChain δ g A₀ k₀‖ ≤ Real.sqrt (beyFrobSq _) := norm_le_sqrt_frobNormSq _
      _ ≤ Real.sqrt (4 * (N : ℝ)) := Real.sqrt_le_sqrt hfrob
      _ = 2 * Real.sqrt (N : ℝ) := by rw [Real.sqrt_mul (by norm_num), hrt4]
  have hdrift_le : ‖((Real.sqrt (1 - δ) ^ m - 1 : ℝ) : ℂ) • matrixOUChain δ g A₀ k₀‖ ≤
      (1 / 4 : ℝ) * (N : ℝ) ^ (-1 + ε) := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |Real.sqrt (1 - δ) ^ m - 1| * ‖matrixOUChain δ g A₀ k₀‖ ≤
        (N : ℝ) ^ (-9 : ℝ) * (2 * Real.sqrt (N : ℝ)) :=
      mul_le_mul ((one_sub_sqrt_pow_le hδ0 (by linarith only [hδ1]) m).trans hmδ)
        hnorm_k₀ (norm_nonneg _) (Real.rpow_pos_of_pos hN_pos _).le
    have hrt : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
      nlinarith [Real.sq_sqrt hN_pos.le, Real.sqrt_nonneg (N : ℝ), hN_ge1]
    have h8 : (N : ℝ) ^ (-9 : ℝ) * (N : ℝ) = (N : ℝ) ^ (-8 : ℝ) := by
      rw [show (-8 : ℝ) = (-9 : ℝ) + 1 by norm_num, Real.rpow_add hN_pos, Real.rpow_one]
    have h2 : (N : ℝ) ^ (-9 : ℝ) * (2 * Real.sqrt (N : ℝ)) ≤ 2 * (N : ℝ) ^ (-8 : ℝ) := by
      have hp := Real.rpow_pos_of_pos hN_pos (-9 : ℝ)
      nlinarith only [hrt, h8, hp]
    have h7 : (N : ℝ) ^ (-7 : ℝ) ≤ 1 / 8 := by
      rw [show (-7 : ℝ) = -((7 : ℕ) : ℝ) by norm_num, Real.rpow_neg hN_pos.le,
        Real.rpow_natCast, inv_le_comm₀ (pow_pos hN_pos 7) (by norm_num)]
      have h16 : (16 : ℝ) ≤ (N : ℝ) ^ (7 : ℕ) :=
        hN_ge16.trans (le_self_pow₀ hN_ge1 (by omega))
      linarith only [h16]
    have h3 : 2 * (N : ℝ) ^ (-8 : ℝ) ≤ (1 / 4 : ℝ) * (N : ℝ) ^ (-1 : ℝ) := by
      rw [show (-8 : ℝ) = (-1 : ℝ) + (-7 : ℝ) by norm_num, Real.rpow_add hN_pos]
      have hp := Real.rpow_pos_of_pos hN_pos (-1 : ℝ)
      nlinarith only [h7, hp]
    have h4 : (N : ℝ) ^ (-1 : ℝ) ≤ (N : ℝ) ^ (-1 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hε])
    linarith only [h1, h2, h3, h4]
  have hnoise_le : (N : ℝ) ^ (-2 : ℝ) / 4 ≤ (1 / 4 : ℝ) * (N : ℝ) ^ (-1 + ε) := by
    have h1 : (N : ℝ) ^ (-2 : ℝ) ≤ (N : ℝ) ^ (-1 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hε])
    linarith only [h1]
  have hw := abs_eigAsc_sub_le_norm
    (isHermitian_matrixOUChain δ g hA₀ (k₀ + m)) (isHermitian_matrixOUChain δ g hA₀ k₀) a
  rw [hdiff_mat] at hw
  have hosc := hw.trans (norm_add_le _ _)
  have htri := abs_sub_le
    (eigAsc (matrixOUChain δ g A₀ (k₀ + m)) (isHermitian_matrixOUChain δ g hA₀ (k₀ + m)) a)
    (eigAsc (matrixOUChain δ g A₀ k₀) (isHermitian_matrixOUChain δ g hA₀ k₀) a)
    (semicircleClassicalLocation N a.rev)
  linarith only [htri, hosc, hdrift_le, hnoise, hnoise_le, hrig]

/-- **Uniform-in-`K` trajectory bulk rigidity for the stationary GUE Dyson chain**:
for every `κ' ∈ (0, 1/2)`, `ε > 0`, and `D > 0`, there exists `N₀ ≥ 1` such that for all
`N ≥ N₀`, all `K : ℕ`, and all `δ ∈ (0, 1/2]` with `K * δ ≤ 1`, outside an event of
`(gaussianMatrixMeasure N).prod (dysonChainMeasure N K)`-probability at most `N ^ (-D)`, every
step `k ≤ K` and every bulk index `a ∈ [κ' N, (1 - κ') N]` satisfies
`|dysonChain δ (extendNoise g) (eigAsc (gaussianEnsemble 2 N g₀) _) k a -
    semicircleClassicalLocation N a.rev| ≤ N ^ (-1 + ε)`. -/
theorem prob_dysonChain_gue_fine_rigidity_compl_le
    {κ' ε D : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hε : 0 < ε) (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N : ℕ), N₀ ≤ N → ∀ (K : ℕ) (δ : ℝ),
      0 < δ → δ ≤ 1 / 2 → (K : ℝ) * δ ≤ 1 →
      ((gaussianMatrixMeasure N).prod (dysonChainMeasure N K)).real
        {p | ¬ ∀ k ≤ K, ∀ a : Fin N,
          κ' * (N : ℝ) ≤ (a.val + 1 : ℝ) → (a.val + 1 : ℝ) ≤ (1 - κ') * (N : ℝ) →
          |dysonChain δ (extendNoise p.2)
              (eigAsc (gaussianEnsemble 2 N p.1) (isHermitian_gaussianEnsemble 2 N p.1)) k a -
            semicircleClassicalLocation N a.rev| ≤ (N : ℝ) ^ (-1 + ε)} ≤ (N : ℝ) ^ (-D) := by
  obtain ⟨N₁, _, hrig⟩ :=
    bulk_eigenvalue_rigidity_gue hκ' (half_pos hε) (by linarith : 0 < D + 11)
  obtain ⟨N₂, hN₂⟩ := eventually_rigidity_aux_bounds (D := D) hε
  refine ⟨max (max N₁ N₂) 16, le_trans (by omega) (le_max_right _ _), fun N hN K δ hδ0 hδ1 hKδ ↦ ?_⟩
  have hN₁' : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN₂' : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN16 : 16 ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ge16 : (16 : ℝ) ≤ N := by exact_mod_cast hN16
  obtain ⟨hNeps, hNfrob, hNnoise⟩ := hN₂ N hN₂'
  let BadTr : Set (Fin (K + 1) → Fin N → ℝ) :=
    {tr | ∃ k : Fin (K + 1), ∃ a : Fin N,
      κ' * (N : ℝ) ≤ (a.val + 1 : ℝ) ∧ (a.val + 1 : ℝ) ≤ (1 - κ') * (N : ℝ) ∧
      (N : ℝ) ^ (-1 + ε) < |tr k a - semicircleClassicalLocation N a.rev|}
  have hBadTr_meas : MeasurableSet BadTr := by
    have heq : BadTr = ⋃ k : Fin (K + 1), ⋃ a : Fin N,
        ⋃ (_ : κ' * (N : ℝ) ≤ (a.val + 1 : ℝ) ∧ (a.val + 1 : ℝ) ≤ (1 - κ') * (N : ℝ)),
          {tr : Fin (K + 1) → Fin N → ℝ |
            (N : ℝ) ^ (-1 + ε) < |tr k a - semicircleClassicalLocation N a.rev|} := by
      ext tr; simp only [BadTr, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨k, a, h1, h2, h3⟩; exact ⟨k, a, ⟨h1, h2⟩, h3⟩
      · rintro ⟨k, a, ⟨h1, h2⟩, h3⟩; exact ⟨k, a, h1, h2, h3⟩
    rw [heq]
    refine MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun _ ↦ ?_
    exact measurableSet_lt measurable_const (continuous_abs.measurable.comp
      (((measurable_pi_apply a).comp (measurable_pi_apply k)).sub_const _))
  let F_dys : (Fin N × Fin N → ℝ) × (Fin K → Fin N × Fin N → ℝ) → Fin (K + 1) → Fin N → ℝ :=
    fun p k ↦ dysonChain δ (extendNoise p.2)
      (eigAsc (gaussianEnsemble 2 N p.1) (isHermitian_gaussianEnsemble 2 N p.1)) k.val
  let F_ou : (Fin N × Fin N → ℝ) × (Fin K → Fin N × Fin N → ℝ) → Fin (K + 1) → Fin N → ℝ :=
    fun p k ↦ eigAsc (matrixOUChain δ (extendNoise p.2) (gaussianEnsemble 2 N p.1) k.val)
      (isHermitian_matrixOUChain δ (extendNoise p.2) (isHermitian_gaussianEnsemble 2 N p.1) k.val)
  have hF_dys_meas : Measurable F_dys :=
    measurable_pi_iff.mpr fun k ↦ measurable_dysonChain_prod N K δ k.val
  have hF_ou_meas : Measurable F_ou :=
    measurable_pi_iff.mpr fun k ↦ measurable_eigAsc_of_measurable
      (measurable_matrixOUChain_prod N K δ k.val)
      (fun p ↦ isHermitian_matrixOUChain δ _ (isHermitian_gaussianEnsemble 2 N p.1) k.val)
  have hlaw_eq : ((gaussianMatrixMeasure N).prod (dysonChainMeasure N K)) (F_dys ⁻¹' BadTr) =
      ((gaussianMatrixMeasure N).prod (dysonChainMeasure N K)) (F_ou ⁻¹' BadTr) := by
    rw [Measure.prod_apply (hF_dys_meas hBadTr_meas), Measure.prod_apply (hF_ou_meas hBadTr_meas)]
    refine lintegral_congr fun g₀ ↦ ?_
    have heq := congrArg (fun ν ↦ ν BadTr)
      (map_dysonChain_eq_map_eigAsc_matrixOUChain δ (isHermitian_gaussianEnsemble 2 N g₀) K)
    have hm1 : Measurable (fun g : Fin K → Fin N × Fin N → ℝ ↦
        fun k : Fin (K + 1) ↦ dysonChain δ (extendNoise g)
          (eigAsc (gaussianEnsemble 2 N g₀) (isHermitian_gaussianEnsemble 2 N g₀)) k.val) :=
      measurable_pi_iff.mpr fun k ↦ measurable_dysonChain K δ _ k.val
    have hm2 : Measurable (fun g : Fin K → Fin N × Fin N → ℝ ↦
        fun k : Fin (K + 1) ↦ eigAsc
          (matrixOUChain δ (extendNoise g) (gaussianEnsemble 2 N g₀) k.val)
          (isHermitian_matrixOUChain δ _ (isHermitian_gaussianEnsemble 2 N g₀) k.val)) :=
      measurable_pi_iff.mpr fun k ↦ measurable_eigAsc_matrixOUChain K δ
        (isHermitian_gaussianEnsemble 2 N g₀) k.val
    rw [Measure.map_apply hm1 hBadTr_meas, Measure.map_apply hm2 hBadTr_meas] at heq
    exact heq
  have hset_eq : {p : (Fin N × Fin N → ℝ) × (Fin K → Fin N × Fin N → ℝ) |
      ¬ ∀ k ≤ K, ∀ a : Fin N,
        κ' * (N : ℝ) ≤ (a.val + 1 : ℝ) → (a.val + 1 : ℝ) ≤ (1 - κ') * (N : ℝ) →
        |dysonChain δ (extendNoise p.2)
            (eigAsc (gaussianEnsemble 2 N p.1) (isHermitian_gaussianEnsemble 2 N p.1)) k a -
          semicircleClassicalLocation N a.rev| ≤ (N : ℝ) ^ (-1 + ε)} = F_dys ⁻¹' BadTr := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, BadTr, F_dys]
    push Not
    constructor
    · rintro ⟨k, hk, a, ha1, ha2, hgt⟩
      exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, a, ha1, ha2, hgt⟩
    · rintro ⟨k, a, ha1, ha2, hgt⟩
      exact ⟨k.val, Nat.lt_succ_iff.mp k.isLt, a, ha1, ha2, hgt⟩
  rw [hset_eq, Measure.real, hlaw_eq]
  let μ := (gaussianMatrixMeasure N).prod (dysonChainMeasure N K)
  have hrig_step : ∀ k ≤ K,
      μ.real {p | ¬ ∀ a : Fin N,
        κ' * (N : ℝ) ≤ (a.val + 1 : ℝ) → (a.val + 1 : ℝ) ≤ (1 - κ') * (N : ℝ) →
        |eigAsc (matrixOUChain δ (extendNoise p.2) (gaussianEnsemble 2 N p.1) k)
            (isHermitian_matrixOUChain δ _ (isHermitian_gaussianEnsemble 2 N p.1) k) a -
          semicircleClassicalLocation N a.rev| ≤ (N : ℝ) ^ (-1 + ε / 2)} ≤
      (N : ℝ) ^ (-(D + 11)) := by
    intro k hk
    let f_eig : Matrix (Fin N) (Fin N) ℂ → Fin N → ℝ := fun M ↦
      if h : M.IsHermitian then eigAsc M h else 0
    have hf_meas : Measurable f_eig := by
      let Hset : Set (Matrix (Fin N) (Fin N) ℂ) := {M | M.IsHermitian}
      have hHclosed : IsClosed Hset :=
        isClosed_eq (Continuous.matrix_conjTranspose continuous_id) continuous_id
      have hsym_herm : ∀ M : Matrix (Fin N) (Fin N) ℂ,
          (((2⁻¹ : ℝ) : ℂ) • (M + Mᴴ)).IsHermitian := fun M ↦ by
        have h1 : (M + Mᴴ).IsHermitian := by
          change (M + Mᴴ)ᴴ = M + Mᴴ
          rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
        exact h1.smul (Complex.conj_ofReal (2⁻¹ : ℝ))
      have hsym_mat : Measurable (fun M : Matrix (Fin N) (Fin N) ℂ ↦
          ((2⁻¹ : ℝ) : ℂ) • (M + Mᴴ)) := by
        rw [Matrix.measurable_iff]; intro i j
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply, smul_eq_mul]
        exact measurable_const.mul (((Matrix.measurable_iff.mp measurable_id) i j).add
          (continuous_star.measurable.comp ((Matrix.measurable_iff.mp measurable_id) j i)))
      have heq : f_eig = fun M ↦ if M ∈ Hset then
          eigAsc (((2⁻¹ : ℝ) : ℂ) • (M + Mᴴ)) (hsym_herm M) else 0 := by
        ext M a
        by_cases hM : M.IsHermitian
        · have hM2 : ((2⁻¹ : ℝ) : ℂ) • (M + Mᴴ) = M := by
            rw [hM.eq]; ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
            push_cast; ring
          have hsub : ∀ {B C : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian) (hC : C.IsHermitian),
              B = C → eigAsc B hB a = eigAsc C hC a := by rintro B _ hB hC rfl; rfl
          simp only [f_eig, hM, dite_true, Hset, Set.mem_ofPred_eq, ite_true]
          exact (hsub _ _ hM2).symm
        · simp only [f_eig, hM, dite_false, Hset, Set.mem_ofPred_eq, ite_false]
      rw [heq]
      exact Measurable.ite hHclosed.measurableSet
        (measurable_eigAsc_of_measurable hsym_mat hsym_herm) measurable_const
    let S_rig : Set (Matrix (Fin N) (Fin N) ℂ) :=
      {M | ∃ a : Fin N, κ' * (N : ℝ) ≤ (a.val + 1 : ℝ) ∧ (a.val + 1 : ℝ) ≤ (1 - κ') * (N : ℝ) ∧
        (N : ℝ) ^ (-1 + ε / 2) < |f_eig M a - semicircleClassicalLocation N a.rev|}
    have hS_meas : MeasurableSet S_rig := by
      have heq : S_rig = ⋃ a : Fin N,
          ⋃ (_ : κ' * (N : ℝ) ≤ (a.val + 1 : ℝ) ∧ (a.val + 1 : ℝ) ≤ (1 - κ') * (N : ℝ)),
            {M : Matrix (Fin N) (Fin N) ℂ |
              (N : ℝ) ^ (-1 + ε / 2) < |f_eig M a - semicircleClassicalLocation N a.rev|} := by
        ext M; simp only [S_rig, Set.mem_ofPred_eq, Set.mem_iUnion]
        constructor
        · rintro ⟨a, h1, h2, h3⟩; exact ⟨a, ⟨h1, h2⟩, h3⟩
        · rintro ⟨a, ⟨h1, h2⟩, h3⟩; exact ⟨a, h1, h2, h3⟩
      rw [heq]
      refine MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun _ ↦
        measurableSet_lt measurable_const (continuous_abs.measurable.comp
          (((measurable_pi_apply a).comp hf_meas).sub_const _))
    have hlaw := congrArg (fun ν ↦ ν.real S_rig)
      (map_matrixOUChain_gue_marginal (N := N) hδ0.le (by linarith only [hδ1]) hk)
    rw [Measure.real, Measure.map_apply (measurable_matrixOUChain_prod N K δ k) hS_meas,
      Measure.real, Measure.map_apply (measurable_gaussianEnsemble_two N) hS_meas] at hlaw
    have hpre1 : {p : (Fin N × Fin N → ℝ) × (Fin K → Fin N × Fin N → ℝ) | ¬ ∀ a : Fin N,
        κ' * (N : ℝ) ≤ (a.val + 1 : ℝ) → (a.val + 1 : ℝ) ≤ (1 - κ') * (N : ℝ) →
        |eigAsc (matrixOUChain δ (extendNoise p.2) (gaussianEnsemble 2 N p.1) k)
            (isHermitian_matrixOUChain δ _ (isHermitian_gaussianEnsemble 2 N p.1) k) a -
          semicircleClassicalLocation N a.rev| ≤ (N : ℝ) ^ (-1 + ε / 2)} =
        (fun p ↦ matrixOUChain δ (extendNoise p.2) (gaussianEnsemble 2 N p.1) k) ⁻¹' S_rig := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, S_rig, f_eig,
        isHermitian_matrixOUChain δ _ (isHermitian_gaussianEnsemble 2 N p.1) k, dite_true]
      push Not; rfl
    have hpre2 : (gaussianEnsemble 2 N) ⁻¹' S_rig = {g | ¬ ∀ a : Fin N,
        κ' * (N : ℝ) ≤ (a.val + 1 : ℝ) → (a.val + 1 : ℝ) ≤ (1 - κ') * (N : ℝ) →
        |(isHermitian_gaussianEnsemble 2 N g).eigenvalues₀ (a.rev.cast (Fintype.card_fin N).symm) -
          semicircleClassicalLocation N a.rev| ≤ (N : ℝ) ^ (-1 + ε / 2)} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S_rig, f_eig,
        isHermitian_gaussianEnsemble 2 N g, dite_true, eigAsc_def]
      push Not; rfl
    rw [hpre1, Measure.real, hlaw, hpre2]
    exact hrig N hN₁'
  have hfrob_step : ∀ k ≤ K,
      μ.real {p | 4 * (N : ℝ) < beyFrobSq
        (matrixOUChain δ (extendNoise p.2) (gaussianEnsemble 2 N p.1) k)} ≤
      (N : ℝ) ^ (-(D + 11)) := by
    intro k hk
    let S_frob : Set (Matrix (Fin N) (Fin N) ℂ) := {M | 4 * (N : ℝ) < beyFrobSq M}
    have hfrob_meas : Measurable (beyFrobSq (N := N)) :=
      Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
        (continuous_norm.measurable.comp ((Matrix.measurable_iff.mp measurable_id) i j)).pow_const 2
    have hS_meas : MeasurableSet S_frob := measurableSet_lt measurable_const hfrob_meas
    have hlaw := congrArg (fun ν ↦ ν.real S_frob)
      (map_matrixOUChain_gue_marginal (N := N) hδ0.le (by linarith only [hδ1]) hk)
    rw [Measure.real, Measure.map_apply (measurable_matrixOUChain_prod N K δ k) hS_meas,
      Measure.real, Measure.map_apply (measurable_gaussianEnsemble_two N) hS_meas] at hlaw
    have hpre2 : (gaussianEnsemble 2 N) ⁻¹' S_frob =
        {g | (2 * (N : ℝ)) ^ 2 < beyFrobSq (gueMat g)} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S_frob, gaussianEnsemble_two_eq_smul_gueMat]
      have hsc : beyFrobSq ((((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) • gueMat g) =
          (N : ℝ)⁻¹ * beyFrobSq (gueMat g) := by
        simp only [frobNormSq_def, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt hN_pos.le, Finset.mul_sum]
      rw [hsc, ← div_eq_inv_mul, lt_div_iff₀ hN_pos]
      constructor <;> intro h <;> nlinarith
    change μ.real ((fun p ↦ matrixOUChain δ (extendNoise p.2) (gaussianEnsemble 2 N p.1) k) ⁻¹'
      S_frob) ≤ _
    rw [Measure.real, hlaw, hpre2]
    have hpb := prob_frobNormSq_gueMat_gt_le (N := N) (2 * (N : ℝ))
    have hexp : -((2 * (N : ℝ)) ^ 2) / 4 = -((N : ℝ) ^ 2) := by ring
    rw [hexp] at hpb
    exact hpb.trans hNfrob
  let δ₀ : ℝ := (N : ℝ) ^ (-9 : ℝ)
  have hδ₀_pos : 0 < δ₀ := Real.rpow_pos_of_pos hN_pos _
  have hδ₀_le : δ₀ ≤ 1 / 2 := by
    have h1 : (16 : ℝ) ≤ (N : ℝ) ^ (9 : ℕ) :=
      hN_ge16.trans (le_self_pow₀ (by linarith only [hN_ge16]) (by omega))
    dsimp only [δ₀]
    rw [show (-9 : ℝ) = -((9 : ℕ) : ℝ) by norm_num, Real.rpow_neg hN_pos.le, Real.rpow_natCast,
      inv_le_comm₀ (pow_pos hN_pos 9) (by norm_num)]
    linarith only [h1]
  have heps_half_le : (N : ℝ) ^ (-1 + ε / 2) ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (-1 + ε) := by
    rw [show (-1 + ε / 2 : ℝ) = (-1 + ε) + (-(ε / 2)) by ring, Real.rpow_add hN_pos, mul_comm]
    exact mul_le_mul_of_nonneg_right hNeps (Real.rpow_pos_of_pos hN_pos _).le
  have h911 : (N : ℝ) ^ (9 : ℕ) * (N : ℝ) ^ (-11 : ℝ) = (N : ℝ) ^ (-2 : ℝ) := by
    rw [← Real.rpow_natCast (N : ℝ) 9, ← Real.rpow_add hN_pos]; norm_num
  have h9le : 9 * (N : ℝ) ^ (-2 : ℝ) ≤ 1 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hN_pos.le,
      Real.rpow_natCast, ← div_eq_mul_inv, div_le_one (pow_pos hN_pos 2)]
    nlinarith only [hN_ge16]
  by_cases hh : δ₀ < δ
  · have hK_lt : (K : ℝ) < (N : ℝ) ^ (9 : ℕ) := by
      have hinv : δ₀ = ((N : ℝ) ^ (9 : ℕ))⁻¹ := by
        dsimp only [δ₀]
        rw [show (-9 : ℝ) = -((9 : ℕ) : ℝ) by norm_num, Real.rpow_neg hN_pos.le, Real.rpow_natCast]
      by_cases hK0 : K = 0
      · subst hK0; simp [pow_pos hN_pos 9]
      · have hlt := lt_of_lt_of_le
          (mul_lt_mul_of_pos_left hh (Nat.cast_pos.mpr (by omega))) hKδ
        rwa [hinv, ← div_eq_mul_inv, div_lt_one (pow_pos hN_pos 9)] at hlt
    have hsub : F_ou ⁻¹' BadTr ⊆ ⋃ k : Fin (K + 1),
        {p | ¬ ∀ a : Fin N,
          κ' * (N : ℝ) ≤ (a.val + 1 : ℝ) → (a.val + 1 : ℝ) ≤ (1 - κ') * (N : ℝ) →
          |eigAsc (matrixOUChain δ (extendNoise p.2) (gaussianEnsemble 2 N p.1) k.val)
              (isHermitian_matrixOUChain δ _ (isHermitian_gaussianEnsemble 2 N p.1) k.val) a -
            semicircleClassicalLocation N a.rev| ≤ (N : ℝ) ^ (-1 + ε / 2)} := by
      intro p hp
      rcases hp with ⟨k, a, ha1, ha2, hgt⟩
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      intro hall
      have hle := (hall a ha1 ha2).trans heps_half_le
      have hpos : 0 < (N : ℝ) ^ (-1 + ε) := Real.rpow_pos_of_pos hN_pos _
      linarith only [hle, hgt, hpos]
    calc (μ (F_ou ⁻¹' BadTr)).toReal
        = μ.real (F_ou ⁻¹' BadTr) := rfl
      _ ≤ μ.real (⋃ k : Fin (K + 1), _) := measureReal_mono hsub
      _ ≤ ∑ k : Fin (K + 1), μ.real _ := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _k : Fin (K + 1), (N : ℝ) ^ (-(D + 11)) :=
          Finset.sum_le_sum fun k _ ↦ hrig_step k.val (Nat.lt_succ_iff.mp k.isLt)
      _ = ((K + 1 : ℕ) : ℝ) * (N : ℝ) ^ (-(D + 11)) := by simp
      _ ≤ (2 * (N : ℝ) ^ (9 : ℕ)) * (N : ℝ) ^ (-(D + 11)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hN_pos _).le
          have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (9 : ℕ) := one_le_pow₀ (by linarith only [hN_ge16])
          push_cast; linarith only [hK_lt, h1]
      _ ≤ (N : ℝ) ^ (-D) := by
          rw [show (-(D + 11) : ℝ) = -D + (-11 : ℝ) by ring, Real.rpow_add hN_pos]
          have heq : 2 * (N : ℝ) ^ (9 : ℕ) * ((N : ℝ) ^ (-D) * (N : ℝ) ^ (-11 : ℝ)) =
              (2 * (N : ℝ) ^ (-2 : ℝ)) * (N : ℝ) ^ (-D) := by
            rw [← h911]; ring
          rw [heq]
          have hp := Real.rpow_pos_of_pos hN_pos (-D)
          have hnn := (Real.rpow_pos_of_pos hN_pos (-2 : ℝ)).le
          nlinarith only [h9le, hp, hnn]
  · push Not at hh
    let L : ℕ := Nat.floor (δ₀ / δ)
    have hratio_ge1 : 1 ≤ δ₀ / δ := (one_le_div hδ0).mpr hh
    have hL_ge1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hratio_ge1).ne'
    have hLδ_le : (L : ℝ) * δ ≤ δ₀ := (le_div_iff₀ hδ0).mp (Nat.floor_le (by positivity))
    have hLδ_ge : δ₀ / 2 ≤ (L : ℝ) * δ := by
      have hlt : δ₀ / δ < (L : ℝ) + 1 := Nat.lt_floor_add_one _
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge1
      have hmul := (div_le_iff₀ hδ0).mp (show δ₀ / δ ≤ 2 * (L : ℝ) by linarith only [hlt, hL1])
      linarith only [hmul]
    let Q : ℕ := K / L
    have hQ_le : (Q : ℝ) ≤ 2 * (N : ℝ) ^ (9 : ℕ) := by
      have hreal : (Q : ℝ) * (L : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Nat.div_mul_le_self K L)
      have hQL : (Q : ℝ) * ((L : ℝ) * δ) ≤ (K : ℝ) * δ := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hreal hδ0.le
      have h1 : (Q : ℝ) * (δ₀ / 2) ≤ 1 :=
        (mul_le_mul_of_nonneg_left hLδ_ge (Nat.cast_nonneg _)).trans (hQL.trans hKδ)
      have hinv : δ₀ = ((N : ℝ) ^ (9 : ℕ))⁻¹ := by
        dsimp only [δ₀]
        rw [show (-9 : ℝ) = -((9 : ℕ) : ℝ) by norm_num, Real.rpow_neg hN_pos.le, Real.rpow_natCast]
      rw [hinv] at h1
      have h2 : (Q : ℝ) / (2 * (N : ℝ) ^ (9 : ℕ)) ≤ 1 := by
        simpa only [div_eq_mul_inv, mul_inv, mul_assoc, mul_comm, mul_left_comm] using h1
      exact (div_le_one (by positivity)).mp h2
    let R_noise : ℝ := (N : ℝ) ^ (-2 : ℝ) / 4
    have hR_pos : 0 < R_noise := by dsimp only [R_noise]; positivity
    let BadWin : Fin (Q + 1) → Set ((Fin N × Fin N → ℝ) × (Fin K → Fin N × Fin N → ℝ)) := fun q ↦
      let k₀ := q.val * L
      let Lq := min L (K - k₀)
      {p | ¬ ∀ a : Fin N,
          κ' * (N : ℝ) ≤ (a.val + 1 : ℝ) → (a.val + 1 : ℝ) ≤ (1 - κ') * (N : ℝ) →
          |eigAsc (matrixOUChain δ (extendNoise p.2) (gaussianEnsemble 2 N p.1) k₀)
              (isHermitian_matrixOUChain δ _ (isHermitian_gaussianEnsemble 2 N p.1) k₀) a -
            semicircleClassicalLocation N a.rev| ≤ (N : ℝ) ^ (-1 + ε / 2)} ∪
      {p | 4 * (N : ℝ) < beyFrobSq
          (matrixOUChain δ (extendNoise p.2) (gaussianEnsemble 2 N p.1) k₀)} ∪
      {p | ∃ m ≤ Lq,
          R_noise < ‖((Real.sqrt δ : ℝ) : ℂ) • ∑ j ∈ Finset.range m,
            ((Real.sqrt (1 - δ) ^ (m - 1 - j) : ℝ) : ℂ) •
              gaussianEnsemble 2 N (extendNoise p.2 (k₀ + j))‖}
    have hsub : F_ou ⁻¹' BadTr ⊆ ⋃ q : Fin (Q + 1), BadWin q := by
      intro p hp
      by_contra hnot
      simp only [Set.mem_iUnion, not_exists] at hnot
      rcases hp with ⟨k, a, ha1, ha2, hgt⟩
      have hk_le : k.val ≤ K := Nat.lt_succ_iff.mp k.isLt
      let q : Fin (Q + 1) := ⟨k.val / L, Nat.lt_succ_of_le (Nat.div_le_div_right hk_le)⟩
      have hgood := hnot q
      simp only [BadWin, Set.mem_union, not_or, Set.mem_ofPred_eq, not_not, not_lt,
        not_exists, not_and] at hgood
      rcases hgood with ⟨⟨hrig_q, hfrob_q⟩, hnoise_q⟩
      let k₀ : ℕ := q.val * L
      let m : ℕ := k.val % L
      have hkm : k₀ + m = k.val := by
        dsimp only [k₀, m, q]; rw [mul_comm]; exact Nat.div_add_mod k.val L
      have hm_le : m ≤ min L (K - k₀) := le_min (Nat.mod_lt k.val (by omega)).le (by omega)
      have hmδ_le : (m : ℝ) * δ ≤ (N : ℝ) ^ (-9 : ℝ) := by
        have hmL : (m : ℝ) ≤ (L : ℝ) := by exact_mod_cast (le_trans hm_le (min_le_left _ _))
        exact (mul_le_mul_of_nonneg_right hmL hδ0.le).trans hLδ_le
      have htot := dyson_ou_window_rigidity_det hN16 hε hδ0.le hδ1
        (isHermitian_gaussianEnsemble 2 N p.1) hmδ_le a
        ((hrig_q a ha1 ha2).trans heps_half_le) hfrob_q (hnoise_q m hm_le)
      have hsub_eig : ∀ {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian),
          A = B → eigAsc A hA a = eigAsc B hB a := by rintro A _ hA hB rfl; rfl
      have hsame : F_ou p k a = eigAsc
          (matrixOUChain δ (extendNoise p.2) (gaussianEnsemble 2 N p.1) (k₀ + m))
          (isHermitian_matrixOUChain δ _ (isHermitian_gaussianEnsemble 2 N p.1) (k₀ + m)) a :=
        hsub_eig _ _ (congrArg (matrixOUChain δ (extendNoise p.2) (gaussianEnsemble 2 N p.1))
          hkm.symm)
      rw [← hsame] at htot
      exact not_lt_of_ge htot hgt
    have hwin_bd : ∀ q : Fin (Q + 1), μ.real (BadWin q) ≤ 3 * (N : ℝ) ^ (-(D + 11)) := by
      intro q
      let k₀ : ℕ := q.val * L
      let Lq : ℕ := min L (K - k₀)
      have hk₀_le : k₀ ≤ K :=
        (Nat.mul_le_mul_right L (Nat.lt_succ_iff.mp q.isLt)).trans (Nat.div_mul_le_self K L)
      have h1 := hrig_step k₀ hk₀_le
      have h2 := hfrob_step k₀ hk₀_le
      have h3 : μ.real {p | ∃ m ≤ Lq,
          R_noise < ‖((Real.sqrt δ : ℝ) : ℂ) • ∑ j ∈ Finset.range m,
            ((Real.sqrt (1 - δ) ^ (m - 1 - j) : ℝ) : ℂ) •
              gaussianEnsemble 2 N (extendNoise p.2 (k₀ + j))‖} ≤ (N : ℝ) ^ (-(D + 11)) := by
        by_cases hLq0 : Lq = 0
        · have hempty : {p : (Fin N × Fin N → ℝ) × (Fin K → Fin N × Fin N → ℝ) | ∃ m ≤ Lq,
              R_noise < ‖((Real.sqrt δ : ℝ) : ℂ) • ∑ j ∈ Finset.range m,
                ((Real.sqrt (1 - δ) ^ (m - 1 - j) : ℝ) : ℂ) •
                  gaussianEnsemble 2 N (extendNoise p.2 (k₀ + j))‖} = ∅ := by
            ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
              not_and, hLq0, Nat.le_zero]
            rintro m rfl
            simp only [Finset.range_zero, Finset.sum_empty, smul_zero, norm_zero, not_lt]
            exact hR_pos.le
          rw [hempty, measureReal_empty]
          exact (Real.rpow_pos_of_pos hN_pos _).le
        · have hLq_ge1 : 1 ≤ Lq := Nat.one_le_iff_ne_zero.mpr hLq0
          have hk₀Lq : k₀ + Lq ≤ K := by dsimp only [Lq]; omega
          have hLqδ_le : (Lq : ℝ) * δ ≤ δ₀ := by
            have hle : (Lq : ℝ) ≤ (L : ℝ) := by exact_mod_cast (min_le_left L (K - k₀))
            exact (mul_le_mul_of_nonneg_right hle hδ0.le).trans hLδ_le
          let E_noise : Set (Fin K → Fin N × Fin N → ℝ) :=
            {g | ∃ m ≤ Lq, R_noise < ‖((Real.sqrt δ : ℝ) : ℂ) • ∑ j ∈ Finset.range m,
              ((Real.sqrt (1 - δ) ^ (m - 1 - j) : ℝ) : ℂ) •
                gaussianEnsemble 2 N (extendNoise g (k₀ + j))‖}
          have hpre : {p : (Fin N × Fin N → ℝ) × (Fin K → Fin N × Fin N → ℝ) | ∃ m ≤ Lq,
              R_noise < ‖((Real.sqrt δ : ℝ) : ℂ) • ∑ j ∈ Finset.range m,
                ((Real.sqrt (1 - δ) ^ (m - 1 - j) : ℝ) : ℂ) •
                  gaussianEnsemble 2 N (extendNoise p.2 (k₀ + j))‖} = Set.univ ×ˢ E_noise := by
            ext p; simp [E_noise]
          rw [hpre, Measure.real, Measure.prod_prod, measure_univ, one_mul]
          have hpb := prob_matrixOUChain_noise_window_gt_le (N := N) (by omega) hLq_ge1 hk₀Lq hδ0
            (hLqδ_le.trans hδ₀_le) hR_pos
          refine hpb.trans (le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
            (by positivity)) hNnoise)
          have hden_le : 4 * (N : ℝ) * (Lq : ℝ) * δ ≤ 4 * (N : ℝ) * δ₀ := by
            rw [mul_assoc (4 * (N : ℝ))]
            exact mul_le_mul_of_nonneg_left hLqδ_le (by positivity)
          have hdiv_ge : R_noise ^ 2 / (4 * (N : ℝ) * δ₀) ≤
              R_noise ^ 2 / (4 * (N : ℝ) * (Lq : ℝ) * δ) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_le
          have heq : R_noise ^ 2 / (4 * (N : ℝ) * δ₀) = (N : ℝ) ^ 4 / 64 := by
            dsimp only [R_noise, δ₀]
            have ha : ((N : ℝ) ^ (-2 : ℝ)) ^ 2 = (N : ℝ) ^ (-4 : ℝ) := by
              rw [← Real.rpow_natCast ((N : ℝ) ^ (-2 : ℝ)) 2, ← Real.rpow_mul hN_pos.le]; norm_num
            have hb : (N : ℝ) * (N : ℝ) ^ (-9 : ℝ) = (N : ℝ) ^ (-8 : ℝ) := by
              rw [show (-8 : ℝ) = 1 + (-9 : ℝ) by norm_num, Real.rpow_add hN_pos, Real.rpow_one]
            have hc : (N : ℝ) ^ (-4 : ℝ) / (N : ℝ) ^ (-8 : ℝ) = (N : ℝ) ^ (4 : ℕ) := by
              rw [← Real.rpow_sub hN_pos, show (-4 : ℝ) - (-8 : ℝ) = (4 : ℕ) by norm_num,
                Real.rpow_natCast]
            rw [div_pow, ha]
            calc (N : ℝ) ^ (-4 : ℝ) / 4 ^ 2 / (4 * (N : ℝ) * (N : ℝ) ^ (-9 : ℝ))
                = ((N : ℝ) ^ (-4 : ℝ) / ((N : ℝ) * (N : ℝ) ^ (-9 : ℝ))) / 64 := by ring
              _ = (N : ℝ) ^ 4 / 64 := by rw [hb, hc]
          rw [neg_div]; linarith only [hdiv_ge, heq]
      dsimp only [BadWin]
      exact (measureReal_union_le _ _).trans (add_le_add
        ((measureReal_union_le _ _).trans (add_le_add h1 h2)) h3) |>.trans_eq (by ring)
    calc (μ (F_ou ⁻¹' BadTr)).toReal
        = μ.real (F_ou ⁻¹' BadTr) := rfl
      _ ≤ μ.real (⋃ q : Fin (Q + 1), BadWin q) := measureReal_mono hsub
      _ ≤ ∑ q : Fin (Q + 1), μ.real (BadWin q) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _q : Fin (Q + 1), 3 * (N : ℝ) ^ (-(D + 11)) :=
          Finset.sum_le_sum fun q _ ↦ hwin_bd q
      _ = ((Q + 1 : ℕ) : ℝ) * (3 * (N : ℝ) ^ (-(D + 11))) := by simp
      _ ≤ (3 * (N : ℝ) ^ (9 : ℕ)) * (3 * (N : ℝ) ^ (-(D + 11))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (9 : ℕ) := one_le_pow₀ (by linarith only [hN_ge16])
          push_cast; linarith only [hQ_le, h1]
      _ ≤ (N : ℝ) ^ (-D) := by
          rw [show (-(D + 11) : ℝ) = -D + (-11 : ℝ) by ring, Real.rpow_add hN_pos]
          have heq : 3 * (N : ℝ) ^ (9 : ℕ) * (3 * ((N : ℝ) ^ (-D) * (N : ℝ) ^ (-11 : ℝ))) =
              (9 * (N : ℝ) ^ (-2 : ℝ)) * (N : ℝ) ^ (-D) := by
            rw [← h911]; ring
          rw [heq]
          have hp := Real.rpow_pos_of_pos hN_pos (-D)
          nlinarith only [h9le, hp]

end FineTrajectoryRigidity

end ProbabilityTheory

end
