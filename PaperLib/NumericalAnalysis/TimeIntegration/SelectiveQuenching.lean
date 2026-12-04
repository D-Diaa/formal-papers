module

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta

/-!
# Variable-Step Integrators and Selective Quenching Error Control

Variable-step one-step rollouts over arbitrary non-uniform meshes `xs : ℕ → ℝ`, discrete
product-sum and exponential telescoping Grönwall global error bounds in terms of `gronwallEnvelope`,
pre-step and post-step selective quenching multi-method rollouts on `X × X × X`, evaluation cost
accounting comparing post-step and pre-step quenching, global error control under arbitrary
threshold functionals (specialized to absolute `absQuench` and mixed `mixedQuench` criteria),
inter-quench trajectory coincidence, and concrete exponential-growth separation witnesses on
nontrivial real normed spaces.

## Main declarations

- `NumericalAnalysis.varStepRollout`, `NumericalAnalysis.varStepRollout_uniform_eq_iterate`,
  `NumericalAnalysis.varStepRollout_shift`, `NumericalAnalysis.norm_varStepRollout_sub_le_geom`,
  `NumericalAnalysis.norm_varStepRollout_sub_le_exp`: variable-step rollout and discrete Grönwall
  global error bounds over non-uniform meshes.
- `NumericalAnalysis.preStepQuenchStep`, `NumericalAnalysis.preStepQuenchRollout`,
  `NumericalAnalysis.postStepQuenchStep`, `NumericalAnalysis.postStepQuenchRollout`,
  `NumericalAnalysis.postStepQuenchRollout_snd_snd`,
  `NumericalAnalysis.preStepQuenchRollout_snd_snd`,
  `NumericalAnalysis.postStepQuenchRollout_eq_ref_of_quench`,
  `NumericalAnalysis.postStepQuenchRollout_of_not_quench`,
  `NumericalAnalysis.postStepQuenchRollout_interQuench_eq`,
  `NumericalAnalysis.postStepQuenchRollout_interQuench_snd_fst_eq`: pre-step and post-step
  selective quenching multi-method rollouts, reference component invariance, and inter-quench
  evolution.
- `NumericalAnalysis.postStepEvalCount`, `NumericalAnalysis.preStepEvalCount`,
  `NumericalAnalysis.postStepEvalCount_le_preStepEvalCount`,
  `NumericalAnalysis.postStepEvalCount_lt_preStepEvalCount_of_exists_quench`: propagator evaluation
  count bounds showing strict savings of post-step over pre-step quenching whenever a quench fires.
- `NumericalAnalysis.norm_postStepQuenchRollout_sub_le_of_bound`,
  `NumericalAnalysis.norm_postStepQuenchRollout_snd_fst_sub_le_of_bound`,
  `NumericalAnalysis.absQuench`, `NumericalAnalysis.mixedQuench`,
  `NumericalAnalysis.norm_postStepQuenchRollout_absQuench_sub_le`,
  `NumericalAnalysis.norm_postStepQuenchRollout_absQuench_le`,
  `NumericalAnalysis.norm_postStepQuenchRollout_mixedQuench_sub_le`,
  `NumericalAnalysis.norm_postStepQuenchRollout_mixedQuench_le`: global error bounds for post-step
  selective quenching under general, absolute, and mixed error thresholds.
- `NumericalAnalysis.exists_unquenched_gt_and_postStepQuench_le`: nontrivial normed-space
  separation witness exhibiting exponential unquenched divergence alongside uniformly bounded
  post-step quenched iterates and strict evaluation-count savings.
-/

@[expose] public section

namespace NumericalAnalysis

/-! ### 1. Variable-Step Rollouts and Discrete Grönwall Error Bounds -/

section VarStep

variable {X : Type*}

/-- Variable-step one-step rollout advancing `w₀ : X` along grid nodes `xs : ℕ → ℝ` via
`w_{n+1} = Φ (xs n) (xs (n + 1) - xs n) w_n`. -/
def varStepRollout (Φ : ℝ → ℝ → X → X) (xs : ℕ → ℝ) (w₀ : X) : ℕ → X
  | 0 => w₀
  | n + 1 => Φ (xs n) (xs (n + 1) - xs n) (varStepRollout Φ xs w₀ n)

/-- Definitional unfolding of `varStepRollout`. -/
lemma varStepRollout_def (Φ : ℝ → ℝ → X → X) (xs : ℕ → ℝ) (w₀ : X) (n : ℕ) :
    varStepRollout Φ xs w₀ n = match n with
      | 0 => w₀
      | m + 1 => Φ (xs m) (xs (m + 1) - xs m) (varStepRollout Φ xs w₀ m) := by
  cases n <;> rfl

/-- At step index `0`, `varStepRollout` evaluates to the initial state `w₀`. -/
@[simp, grind =] lemma varStepRollout_zero (Φ : ℝ → ℝ → X → X) (xs : ℕ → ℝ) (w₀ : X) :
    varStepRollout Φ xs w₀ 0 = w₀ := rfl

/-- Recursive step `n + 1` of `varStepRollout`. -/
@[simp, grind =] lemma varStepRollout_succ (Φ : ℝ → ℝ → X → X) (xs : ℕ → ℝ) (w₀ : X) (n : ℕ) :
    varStepRollout Φ xs w₀ (n + 1) =
      Φ (xs n) (xs (n + 1) - xs n) (varStepRollout Φ xs w₀ n) := rfl

/-- On a uniform grid `xs m = m * h` with an autonomous propagator `fun _ ↦ Φ₀`, `varStepRollout`
agrees with the `n`-fold iterate `(Φ₀ h)^[n] w₀`. -/
theorem varStepRollout_uniform_eq_iterate (Φ₀ : ℝ → X → X) (h : ℝ) (w₀ : X) (n : ℕ) :
    varStepRollout (fun _ ↦ Φ₀) (fun m ↦ (m : ℝ) * h) w₀ n = (Φ₀ h)^[n] w₀ := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [varStepRollout_succ, ih, Function.iterate_succ_apply']
    have hdiff : ((m + 1 : ℕ) : ℝ) * h - (m : ℝ) * h = h := by push_cast; ring
    rw [hdiff]

/-- Restarting `varStepRollout` from index `k` with state `varStepRollout Φ xs w₀ k` over shifted
nodes `fun j ↦ xs (k + j)` reproduces `varStepRollout Φ xs w₀ (k + d)`. -/
theorem varStepRollout_shift (Φ : ℝ → ℝ → X → X) (xs : ℕ → ℝ) (w₀ : X) (k d : ℕ) :
    varStepRollout Φ (fun j ↦ xs (k + j)) (varStepRollout Φ xs w₀ k) d =
      varStepRollout Φ xs w₀ (k + d) := by
  induction d with
  | zero => simp
  | succ m ih =>
    rw [varStepRollout_succ, ih, ← Nat.add_assoc, varStepRollout_succ]

end VarStep

section VarStepGronwall

variable {X : Type*} [NormedAddCommGroup X]

/-- Variable-step discrete Grönwall global error bound in finite product-sum form. -/
theorem norm_varStepRollout_sub_le_geom {Φ : ℝ → ℝ → X → X} {y : ℝ → X} {xs : ℕ → ℝ}
    {Λ C_loc : ℝ} {p n : ℕ} (w₀ : X)
    (hh : ∀ m < n, 0 ≤ xs (m + 1) - xs m) (hΛ : 0 ≤ Λ)
    (hstab : ∀ m < n, ∀ u v : X,
      ‖Φ (xs m) (xs (m + 1) - xs m) u - Φ (xs m) (xs (m + 1) - xs m) v‖ ≤
        (1 + (xs (m + 1) - xs m) * Λ) * ‖u - v‖)
    (hloc : ∀ m < n,
      ‖Φ (xs m) (xs (m + 1) - xs m) (y (xs m)) - y (xs (m + 1))‖ ≤
        C_loc * (xs (m + 1) - xs m) ^ (p + 1)) :
    ‖varStepRollout Φ xs w₀ n - y (xs n)‖ ≤
      (∏ j ∈ Finset.range n, (1 + (xs (j + 1) - xs j) * Λ)) * ‖w₀ - y (xs 0)‖ +
        ∑ j ∈ Finset.range n,
          C_loc * (xs (j + 1) - xs j) ^ (p + 1) *
            ∏ k ∈ Finset.Ico (j + 1) n, (1 + (xs (k + 1) - xs k) * Λ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hm_ih := ih (fun k hk ↦ hh k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hstab k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hloc k (Nat.lt_succ_of_lt hk))
    have hm_lt : m < m + 1 := Nat.lt_succ_self m
    have hα_nonneg : 0 ≤ 1 + (xs (m + 1) - xs m) * Λ :=
      add_nonneg zero_le_one (mul_nonneg (hh m hm_lt) hΛ)
    have hsplit : varStepRollout Φ xs w₀ (m + 1) - y (xs (m + 1)) =
        (Φ (xs m) (xs (m + 1) - xs m) (varStepRollout Φ xs w₀ m) -
          Φ (xs m) (xs (m + 1) - xs m) (y (xs m))) +
        (Φ (xs m) (xs (m + 1) - xs m) (y (xs m)) - y (xs (m + 1))) := by
      rw [varStepRollout_succ, sub_add_sub_cancel]
    have hstep : ‖varStepRollout Φ xs w₀ (m + 1) - y (xs (m + 1))‖ ≤
        (1 + (xs (m + 1) - xs m) * Λ) * ‖varStepRollout Φ xs w₀ m - y (xs m)‖ +
          C_loc * (xs (m + 1) - xs m) ^ (p + 1) := by
      calc
        ‖varStepRollout Φ xs w₀ (m + 1) - y (xs (m + 1))‖
            ≤ ‖Φ (xs m) (xs (m + 1) - xs m) (varStepRollout Φ xs w₀ m) -
                  Φ (xs m) (xs (m + 1) - xs m) (y (xs m))‖ +
                ‖Φ (xs m) (xs (m + 1) - xs m) (y (xs m)) - y (xs (m + 1))‖ :=
              hsplit ▸ norm_add_le _ _
        _ ≤ (1 + (xs (m + 1) - xs m) * Λ) * ‖varStepRollout Φ xs w₀ m - y (xs m)‖ +
              C_loc * (xs (m + 1) - xs m) ^ (p + 1) :=
            add_le_add (hstab m hm_lt _ _) (hloc m hm_lt)
    refine hstep.trans ((add_le_add (mul_le_mul_of_nonneg_left hm_ih hα_nonneg) le_rfl).trans_eq ?_)
    rw [mul_add, ← mul_assoc, Finset.prod_range_succ, mul_comm (1 + (xs (m + 1) - xs m) * Λ)]
    rw [Finset.mul_sum, Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, mul_one]
    have hsum_eq :
        (∑ j ∈ Finset.range m,
          (1 + (xs (m + 1) - xs m) * Λ) *
            (C_loc * (xs (j + 1) - xs j) ^ (p + 1) *
              ∏ k ∈ Finset.Ico (j + 1) m, (1 + (xs (k + 1) - xs k) * Λ))) =
          ∑ j ∈ Finset.range m,
            C_loc * (xs (j + 1) - xs j) ^ (p + 1) *
              ∏ k ∈ Finset.Ico (j + 1) (m + 1), (1 + (xs (k + 1) - xs k) * Λ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j + 1 ≤ m := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
      rw [Finset.prod_Ico_succ_top hj_le]
      ring
    rw [hsum_eq, add_assoc]

private lemma sum_Ico_sub_eq (xs : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (xs (k + 1) - xs k) = xs b - xs a := by
  rw [Finset.sum_Ico_eq_sum_range]
  have htele := Finset.sum_range_sub (fun i ↦ xs (a + i)) (b - a)
  simpa [Nat.add_sub_of_le hab, Nat.add_assoc] using htele

private lemma prod_Ico_one_add_mul_le_exp {xs : ℕ → ℝ} {Λ : ℝ} {a b : ℕ} (hab : a ≤ b)
    (hh : ∀ k ∈ Finset.Ico a b, 0 ≤ xs (k + 1) - xs k) (hΛ : 0 ≤ Λ) :
    ∏ k ∈ Finset.Ico a b, (1 + (xs (k + 1) - xs k) * Λ) ≤ Real.exp (Λ * (xs b - xs a)) := by
  calc
    ∏ k ∈ Finset.Ico a b, (1 + (xs (k + 1) - xs k) * Λ)
        ≤ ∏ k ∈ Finset.Ico a b, Real.exp (Λ * (xs (k + 1) - xs k)) := by
          refine Finset.prod_le_prod₀ (fun k hk ↦ ?_) (fun k _ ↦ ?_)
          · exact add_nonneg zero_le_one (mul_nonneg (hh k hk) hΛ)
          · linarith [Real.add_one_le_exp (Λ * (xs (k + 1) - xs k))]
    _ = Real.exp (∑ k ∈ Finset.Ico a b, Λ * (xs (k + 1) - xs k)) := by rw [Real.exp_sum]
    _ = Real.exp (Λ * (xs b - xs a)) := by rw [← Finset.mul_sum, sum_Ico_sub_eq xs hab]

private lemma sum_step_mul_exp_le_gronwallEnvelope {xs : ℕ → ℝ} {Λ : ℝ} {n : ℕ}
    (hΛ : 0 ≤ Λ) :
    ∑ j ∈ Finset.range n, (xs (j + 1) - xs j) * Real.exp (Λ * (xs n - xs (j + 1))) ≤
      gronwallEnvelope Λ (xs n - xs 0) := by
  rcases hΛ.eq_or_lt with rfl | hΛ_pos
  · rw [gronwallEnvelope_zero_left]
    simp only [zero_mul, Real.exp_zero, mul_one, Finset.sum_range_sub xs n, le_rfl]
  · rw [gronwallEnvelope_of_ne_zero hΛ_pos.ne', le_div_iff₀ hΛ_pos, mul_comm _ Λ, Finset.mul_sum]
    have hterm : ∀ j ∈ Finset.range n,
        Λ * ((xs (j + 1) - xs j) * Real.exp (Λ * (xs n - xs (j + 1)))) ≤
          Real.exp (Λ * (xs n - xs j)) - Real.exp (Λ * (xs n - xs (j + 1))) := by
      intro j _
      have hexp_le : Λ * (xs (j + 1) - xs j) ≤ Real.exp (Λ * (xs (j + 1) - xs j)) - 1 := by
        linarith [Real.add_one_le_exp (Λ * (xs (j + 1) - xs j))]
      have hmul := mul_le_mul_of_nonneg_right hexp_le
        (Real.exp_nonneg (Λ * (xs n - xs (j + 1))))
      have hlin : Λ * (xs (j + 1) - xs j) + Λ * (xs n - xs (j + 1)) = Λ * (xs n - xs j) := by
        ring
      calc
        Λ * ((xs (j + 1) - xs j) * Real.exp (Λ * (xs n - xs (j + 1))))
            = Λ * (xs (j + 1) - xs j) * Real.exp (Λ * (xs n - xs (j + 1))) := by ring
        _ ≤ (Real.exp (Λ * (xs (j + 1) - xs j)) - 1) *
              Real.exp (Λ * (xs n - xs (j + 1))) := hmul
        _ = Real.exp (Λ * (xs (j + 1) - xs j)) * Real.exp (Λ * (xs n - xs (j + 1))) -
              Real.exp (Λ * (xs n - xs (j + 1))) := by ring
        _ = Real.exp (Λ * (xs n - xs j)) - Real.exp (Λ * (xs n - xs (j + 1))) := by
            rw [← Real.exp_add, hlin]
    calc
      ∑ j ∈ Finset.range n, Λ * ((xs (j + 1) - xs j) * Real.exp (Λ * (xs n - xs (j + 1))))
          ≤ ∑ j ∈ Finset.range n,
              (Real.exp (Λ * (xs n - xs j)) - Real.exp (Λ * (xs n - xs (j + 1)))) :=
            Finset.sum_le_sum hterm
      _ = Real.exp (Λ * (xs n - xs 0)) - Real.exp (Λ * (xs n - xs n)) :=
          Finset.sum_range_sub' (fun j ↦ Real.exp (Λ * (xs n - xs j))) n
      _ = Real.exp (Λ * (xs n - xs 0)) - 1 := by simp

/-- Variable-step discrete Grönwall global error bound in exponential `gronwallEnvelope` form.
Requires `0 ≤ xs (m + 1) - xs m ≤ hmax`, `0 ≤ Λ`, `0 ≤ C_loc`, `(1 + h_m Λ)`-Lipschitz steps,
and order-`(p + 1)` local truncation errors for `m < n`. -/
theorem norm_varStepRollout_sub_le_exp {Φ : ℝ → ℝ → X → X} {y : ℝ → X} {xs : ℕ → ℝ}
    {hmax Λ C_loc : ℝ} {p n : ℕ} (w₀ : X)
    (hh_nonneg : ∀ m < n, 0 ≤ xs (m + 1) - xs m)
    (hh_le : ∀ m < n, xs (m + 1) - xs m ≤ hmax)
    (hΛ : 0 ≤ Λ) (hC : 0 ≤ C_loc)
    (hstab : ∀ m < n, ∀ u v : X,
      ‖Φ (xs m) (xs (m + 1) - xs m) u - Φ (xs m) (xs (m + 1) - xs m) v‖ ≤
        (1 + (xs (m + 1) - xs m) * Λ) * ‖u - v‖)
    (hloc : ∀ m < n,
      ‖Φ (xs m) (xs (m + 1) - xs m) (y (xs m)) - y (xs (m + 1))‖ ≤
        C_loc * (xs (m + 1) - xs m) ^ (p + 1)) :
    ‖varStepRollout Φ xs w₀ n - y (xs n)‖ ≤
      Real.exp (Λ * (xs n - xs 0)) * ‖w₀ - y (xs 0)‖ +
        C_loc * hmax ^ p * gronwallEnvelope Λ (xs n - xs 0) := by
  cases n with
  | zero => simp [gronwallEnvelope_zero_right]
  | succ m =>
    have hhmax : 0 ≤ hmax :=
      (hh_nonneg 0 (Nat.succ_pos m)).trans (hh_le 0 (Nat.succ_pos m))
    have hgeom := norm_varStepRollout_sub_le_geom w₀ hh_nonneg hΛ hstab hloc
    have hprod0 :
        ∏ j ∈ Finset.range (m + 1), (1 + (xs (j + 1) - xs j) * Λ) ≤
          Real.exp (Λ * (xs (m + 1) - xs 0)) := by
      rw [← Nat.Ico_zero_eq_range]
      exact prod_Ico_one_add_mul_le_exp (Nat.zero_le (m + 1))
        (fun k hk ↦ hh_nonneg k (Finset.mem_Ico.mp hk).2) hΛ
    have hsum_term : ∀ j ∈ Finset.range (m + 1),
        C_loc * (xs (j + 1) - xs j) ^ (p + 1) *
            ∏ k ∈ Finset.Ico (j + 1) (m + 1), (1 + (xs (k + 1) - xs k) * Λ) ≤
          (C_loc * hmax ^ p) *
            ((xs (j + 1) - xs j) * Real.exp (Λ * (xs (m + 1) - xs (j + 1)))) := by
      intro j hj
      have hj_lt : j < m + 1 := Finset.mem_range.mp hj
      have hj_le : j + 1 ≤ m + 1 := Nat.succ_le_of_lt hj_lt
      have hhj_nonneg : 0 ≤ xs (j + 1) - xs j := hh_nonneg j hj_lt
      have hpow_le : (xs (j + 1) - xs j) ^ (p + 1) ≤ hmax ^ p * (xs (j + 1) - xs j) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hhj_nonneg (hh_le j hj_lt) p) hhj_nonneg
      have hprod_j :
          ∏ k ∈ Finset.Ico (j + 1) (m + 1), (1 + (xs (k + 1) - xs k) * Λ) ≤
            Real.exp (Λ * (xs (m + 1) - xs (j + 1))) :=
        prod_Ico_one_add_mul_le_exp hj_le (fun k hk ↦ hh_nonneg k (Finset.mem_Ico.mp hk).2) hΛ
      have hprod_nonneg :
          0 ≤ ∏ k ∈ Finset.Ico (j + 1) (m + 1), (1 + (xs (k + 1) - xs k) * Λ) :=
        Finset.prod_nonneg fun k hk ↦
          add_nonneg zero_le_one (mul_nonneg (hh_nonneg k (Finset.mem_Ico.mp hk).2) hΛ)
      calc
        C_loc * (xs (j + 1) - xs j) ^ (p + 1) *
            ∏ k ∈ Finset.Ico (j + 1) (m + 1), (1 + (xs (k + 1) - xs k) * Λ)
            ≤ C_loc * (hmax ^ p * (xs (j + 1) - xs j)) *
                ∏ k ∈ Finset.Ico (j + 1) (m + 1), (1 + (xs (k + 1) - xs k) * Λ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hC) hprod_nonneg
        _ ≤ C_loc * (hmax ^ p * (xs (j + 1) - xs j)) *
              Real.exp (Λ * (xs (m + 1) - xs (j + 1))) :=
            mul_le_mul_of_nonneg_left hprod_j
              (mul_nonneg hC (mul_nonneg (pow_nonneg hhmax p) hhj_nonneg))
        _ = (C_loc * hmax ^ p) *
              ((xs (j + 1) - xs j) * Real.exp (Λ * (xs (m + 1) - xs (j + 1)))) := by ring
    have hsum_le :
        (∑ j ∈ Finset.range (m + 1),
          C_loc * (xs (j + 1) - xs j) ^ (p + 1) *
            ∏ k ∈ Finset.Ico (j + 1) (m + 1), (1 + (xs (k + 1) - xs k) * Λ)) ≤
          C_loc * hmax ^ p * gronwallEnvelope Λ (xs (m + 1) - xs 0) := by
      calc
        (∑ j ∈ Finset.range (m + 1),
          C_loc * (xs (j + 1) - xs j) ^ (p + 1) *
            ∏ k ∈ Finset.Ico (j + 1) (m + 1), (1 + (xs (k + 1) - xs k) * Λ))
            ≤ ∑ j ∈ Finset.range (m + 1),
                (C_loc * hmax ^ p) *
                  ((xs (j + 1) - xs j) * Real.exp (Λ * (xs (m + 1) - xs (j + 1)))) :=
              Finset.sum_le_sum hsum_term
        _ = (C_loc * hmax ^ p) *
              ∑ j ∈ Finset.range (m + 1),
                (xs (j + 1) - xs j) * Real.exp (Λ * (xs (m + 1) - xs (j + 1))) := by
            rw [Finset.mul_sum]
        _ ≤ C_loc * hmax ^ p * gronwallEnvelope Λ (xs (m + 1) - xs 0) :=
            mul_le_mul_of_nonneg_left
              (sum_step_mul_exp_le_gronwallEnvelope hΛ)
              (mul_nonneg hC (pow_nonneg hhmax p))
    exact hgeom.trans (add_le_add (mul_le_mul_of_nonneg_right hprod0 (norm_nonneg _)) hsum_le)

end VarStepGronwall

/-! ### 2. Selective Quenching Multi-Method Rollouts and Evaluation Accounting -/

section SelectiveQuenching

variable {X : Type*}

/-- Single step of the pre-step selective quenching multi-method integrator on `X × X × X`:
before evaluating `Φr` and `Φv`, reset both working components to the reference state `s.2.2`
if `quench k s.1 s.2.2` holds. -/
def preStepQuenchStep (Φr Φv Φz : ℝ → ℝ → X → X) (quench : ℕ → X → X → Bool)
    (k : ℕ) (x h : ℝ) (s : X × X × X) : X × X × X :=
  let r₀ := if quench k s.1 s.2.2 then s.2.2 else s.1
  let v₀ := if quench k s.1 s.2.2 then s.2.2 else s.2.1
  (Φr x h r₀, Φv x h v₀, Φz x h s.2.2)

/-- Definitional unfolding of `preStepQuenchStep`. -/
lemma preStepQuenchStep_def (Φr Φv Φz : ℝ → ℝ → X → X) (quench : ℕ → X → X → Bool)
    (k : ℕ) (x h : ℝ) (s : X × X × X) :
    preStepQuenchStep Φr Φv Φz quench k x h s =
      (Φr x h (if quench k s.1 s.2.2 then s.2.2 else s.1),
       Φv x h (if quench k s.1 s.2.2 then s.2.2 else s.2.1),
       Φz x h s.2.2) := rfl

/-- Evaluation formula for `preStepQuenchStep`. -/
@[simp, grind =] lemma preStepQuenchStep_apply (Φr Φv Φz : ℝ → ℝ → X → X)
    (quench : ℕ → X → X → Bool) (k : ℕ) (x h : ℝ) (s : X × X × X) :
    preStepQuenchStep Φr Φv Φz quench k x h s =
      (Φr x h (if quench k s.1 s.2.2 then s.2.2 else s.1),
       Φv x h (if quench k s.1 s.2.2 then s.2.2 else s.2.1),
       Φz x h s.2.2) := rfl

/-- The third (reference) component of `preStepQuenchStep` always advances via `Φz`. -/
lemma preStepQuenchStep_snd_snd (Φr Φv Φz : ℝ → ℝ → X → X) (quench : ℕ → X → X → Bool)
    (k : ℕ) (x h : ℝ) (s : X × X × X) :
    (preStepQuenchStep Φr Φv Φz quench k x h s).2.2 = Φz x h s.2.2 := rfl

/-- Pre-step selective quenching rollout advancing `(w₀, w₀, w₀)` along mesh `xs : ℕ → ℝ`. -/
def preStepQuenchRollout (Φr Φv Φz : ℝ → ℝ → X → X) (quench : ℕ → X → X → Bool)
    (xs : ℕ → ℝ) (w₀ : X) : ℕ → X × X × X
  | 0 => (w₀, w₀, w₀)
  | n + 1 =>
    preStepQuenchStep Φr Φv Φz quench n (xs n) (xs (n + 1) - xs n)
      (preStepQuenchRollout Φr Φv Φz quench xs w₀ n)

/-- Definitional unfolding of `preStepQuenchRollout`. -/
lemma preStepQuenchRollout_def (Φr Φv Φz : ℝ → ℝ → X → X) (quench : ℕ → X → X → Bool)
    (xs : ℕ → ℝ) (w₀ : X) (n : ℕ) :
    preStepQuenchRollout Φr Φv Φz quench xs w₀ n = match n with
      | 0 => (w₀, w₀, w₀)
      | m + 1 => preStepQuenchStep Φr Φv Φz quench m (xs m) (xs (m + 1) - xs m)
          (preStepQuenchRollout Φr Φv Φz quench xs w₀ m) := by
  cases n <;> rfl

/-- At step `0`, `preStepQuenchRollout` equals `(w₀, w₀, w₀)`. -/
@[simp, grind =] lemma preStepQuenchRollout_zero (Φr Φv Φz : ℝ → ℝ → X → X)
    (quench : ℕ → X → X → Bool) (xs : ℕ → ℝ) (w₀ : X) :
    preStepQuenchRollout Φr Φv Φz quench xs w₀ 0 = (w₀, w₀, w₀) := rfl

/-- Recursive step `n + 1` of `preStepQuenchRollout`. -/
@[simp, grind =] lemma preStepQuenchRollout_succ (Φr Φv Φz : ℝ → ℝ → X → X)
    (quench : ℕ → X → X → Bool) (xs : ℕ → ℝ) (w₀ : X) (n : ℕ) :
    preStepQuenchRollout Φr Φv Φz quench xs w₀ (n + 1) =
      preStepQuenchStep Φr Φv Φz quench n (xs n) (xs (n + 1) - xs n)
        (preStepQuenchRollout Φr Φv Φz quench xs w₀ n) := rfl

/-- The reference component `.2.2` of `preStepQuenchRollout` coincides identically with
`varStepRollout Φz xs w₀`. -/
@[simp, grind =] theorem preStepQuenchRollout_snd_snd (Φr Φv Φz : ℝ → ℝ → X → X)
    (quench : ℕ → X → X → Bool) (xs : ℕ → ℝ) (w₀ : X) (n : ℕ) :
    (preStepQuenchRollout Φr Φv Φz quench xs w₀ n).2.2 = varStepRollout Φz xs w₀ n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [preStepQuenchRollout_succ, preStepQuenchStep_snd_snd, ih, varStepRollout_succ]

/-- Single step of the post-step selective quenching multi-method integrator on `X × X × X`:
advances all three components `(r', v', z')`, and replaces `(r', v', z')` with `(z', z', z')`
whenever `quench k r' z'` holds. -/
def postStepQuenchStep (Φr Φv Φz : ℝ → ℝ → X → X) (quench : ℕ → X → X → Bool)
    (k : ℕ) (x h : ℝ) (s : X × X × X) : X × X × X :=
  let r' := Φr x h s.1
  let v' := Φv x h s.2.1
  let z' := Φz x h s.2.2
  if quench k r' z' then (z', z', z') else (r', v', z')

/-- Definitional unfolding of `postStepQuenchStep`. -/
lemma postStepQuenchStep_def (Φr Φv Φz : ℝ → ℝ → X → X) (quench : ℕ → X → X → Bool)
    (k : ℕ) (x h : ℝ) (s : X × X × X) :
    postStepQuenchStep Φr Φv Φz quench k x h s =
      if quench k (Φr x h s.1) (Φz x h s.2.2) then
        (Φz x h s.2.2, Φz x h s.2.2, Φz x h s.2.2)
      else (Φr x h s.1, Φv x h s.2.1, Φz x h s.2.2) := rfl

/-- Evaluation formula for `postStepQuenchStep`. -/
@[simp, grind =] lemma postStepQuenchStep_apply (Φr Φv Φz : ℝ → ℝ → X → X)
    (quench : ℕ → X → X → Bool) (k : ℕ) (x h : ℝ) (s : X × X × X) :
    postStepQuenchStep Φr Φv Φz quench k x h s =
      if quench k (Φr x h s.1) (Φz x h s.2.2) then
        (Φz x h s.2.2, Φz x h s.2.2, Φz x h s.2.2)
      else (Φr x h s.1, Φv x h s.2.1, Φz x h s.2.2) := rfl

/-- The third (reference) component of `postStepQuenchStep` always advances via `Φz`. -/
lemma postStepQuenchStep_snd_snd (Φr Φv Φz : ℝ → ℝ → X → X) (quench : ℕ → X → X → Bool)
    (k : ℕ) (x h : ℝ) (s : X × X × X) :
    (postStepQuenchStep Φr Φv Φz quench k x h s).2.2 = Φz x h s.2.2 := by
  rw [postStepQuenchStep_apply]
  split_ifs <;> rfl

/-- Post-step selective quenching rollout advancing `(w₀, w₀, w₀)` along mesh `xs : ℕ → ℝ`,
evaluating the quench predicate at step index `n + 1` after step `n → n + 1`. -/
def postStepQuenchRollout (Φr Φv Φz : ℝ → ℝ → X → X) (quench : ℕ → X → X → Bool)
    (xs : ℕ → ℝ) (w₀ : X) : ℕ → X × X × X
  | 0 => (w₀, w₀, w₀)
  | n + 1 =>
    postStepQuenchStep Φr Φv Φz quench (n + 1) (xs n) (xs (n + 1) - xs n)
      (postStepQuenchRollout Φr Φv Φz quench xs w₀ n)

/-- Definitional unfolding of `postStepQuenchRollout`. -/
lemma postStepQuenchRollout_def (Φr Φv Φz : ℝ → ℝ → X → X) (quench : ℕ → X → X → Bool)
    (xs : ℕ → ℝ) (w₀ : X) (n : ℕ) :
    postStepQuenchRollout Φr Φv Φz quench xs w₀ n = match n with
      | 0 => (w₀, w₀, w₀)
      | m + 1 => postStepQuenchStep Φr Φv Φz quench (m + 1) (xs m) (xs (m + 1) - xs m)
          (postStepQuenchRollout Φr Φv Φz quench xs w₀ m) := by
  cases n <;> rfl

/-- At step `0`, `postStepQuenchRollout` equals `(w₀, w₀, w₀)`. -/
@[simp, grind =] lemma postStepQuenchRollout_zero (Φr Φv Φz : ℝ → ℝ → X → X)
    (quench : ℕ → X → X → Bool) (xs : ℕ → ℝ) (w₀ : X) :
    postStepQuenchRollout Φr Φv Φz quench xs w₀ 0 = (w₀, w₀, w₀) := rfl

/-- Recursive step `n + 1` of `postStepQuenchRollout`. -/
@[simp, grind =] lemma postStepQuenchRollout_succ (Φr Φv Φz : ℝ → ℝ → X → X)
    (quench : ℕ → X → X → Bool) (xs : ℕ → ℝ) (w₀ : X) (n : ℕ) :
    postStepQuenchRollout Φr Φv Φz quench xs w₀ (n + 1) =
      postStepQuenchStep Φr Φv Φz quench (n + 1) (xs n) (xs (n + 1) - xs n)
        (postStepQuenchRollout Φr Φv Φz quench xs w₀ n) := rfl

/-- The reference component `.2.2` of `postStepQuenchRollout` coincides identically with
`varStepRollout Φz xs w₀`. -/
@[simp, grind =] theorem postStepQuenchRollout_snd_snd (Φr Φv Φz : ℝ → ℝ → X → X)
    (quench : ℕ → X → X → Bool) (xs : ℕ → ℝ) (w₀ : X) (n : ℕ) :
    (postStepQuenchRollout Φr Φv Φz quench xs w₀ n).2.2 = varStepRollout Φz xs w₀ n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [postStepQuenchRollout_succ, postStepQuenchStep_snd_snd, ih, varStepRollout_succ]

/-- When `quench (n + 1)` fires on the candidate `(r', z')` at step `n + 1`, both `.1` and `.2.1`
of `postStepQuenchRollout` are reset to `varStepRollout Φz xs w₀ (n + 1)`. -/
theorem postStepQuenchRollout_eq_ref_of_quench (Φr Φv Φz : ℝ → ℝ → X → X)
    (quench : ℕ → X → X → Bool) (xs : ℕ → ℝ) (w₀ : X) (n : ℕ)
    (hq : quench (n + 1)
      (Φr (xs n) (xs (n + 1) - xs n) (postStepQuenchRollout Φr Φv Φz quench xs w₀ n).1)
      (varStepRollout Φz xs w₀ (n + 1)) = true) :
    (postStepQuenchRollout Φr Φv Φz quench xs w₀ (n + 1)).1 =
        varStepRollout Φz xs w₀ (n + 1) ∧
      (postStepQuenchRollout Φr Φv Φz quench xs w₀ (n + 1)).2.1 =
        varStepRollout Φz xs w₀ (n + 1) := by
  rw [postStepQuenchRollout_succ, postStepQuenchStep_apply, postStepQuenchRollout_snd_snd]
  rw [varStepRollout_succ] at hq
  rw [hq]
  simp [varStepRollout_succ]

/-- When `quench (n + 1)` does not fire at step `n + 1`, `postStepQuenchRollout` keeps all three
propagator outputs `(r', v', z')`. -/
theorem postStepQuenchRollout_of_not_quench (Φr Φv Φz : ℝ → ℝ → X → X)
    (quench : ℕ → X → X → Bool) (xs : ℕ → ℝ) (w₀ : X) (n : ℕ)
    (hq : quench (n + 1)
      (Φr (xs n) (xs (n + 1) - xs n) (postStepQuenchRollout Φr Φv Φz quench xs w₀ n).1)
      (varStepRollout Φz xs w₀ (n + 1)) = false) :
    postStepQuenchRollout Φr Φv Φz quench xs w₀ (n + 1) =
      (Φr (xs n) (xs (n + 1) - xs n) (postStepQuenchRollout Φr Φv Φz quench xs w₀ n).1,
       Φv (xs n) (xs (n + 1) - xs n) (postStepQuenchRollout Φr Φv Φz quench xs w₀ n).2.1,
       varStepRollout Φz xs w₀ (n + 1)) := by
  rw [postStepQuenchRollout_succ, postStepQuenchStep_apply, postStepQuenchRollout_snd_snd]
  rw [varStepRollout_succ] at hq
  rw [hq]
  simp [varStepRollout_succ]

private lemma postStepQuenchRollout_interQuench_aux (Φr Φv Φz : ℝ → ℝ → X → X)
    (quench : ℕ → X → X → Bool) (xs : ℕ → ℝ) (w₀ : X) (k : ℕ)
    (hk_fst : (postStepQuenchRollout Φr Φv Φz quench xs w₀ k).1 = varStepRollout Φz xs w₀ k)
    (hk_snd : (postStepQuenchRollout Φr Φv Φz quench xs w₀ k).2.1 = varStepRollout Φz xs w₀ k)
    (d : ℕ)
    (hno : ∀ j < d,
      quench (k + j + 1)
        (Φr (xs (k + j)) (xs (k + j + 1) - xs (k + j))
          (postStepQuenchRollout Φr Φv Φz quench xs w₀ (k + j)).1)
        (varStepRollout Φz xs w₀ (k + j + 1)) = false) :
    (postStepQuenchRollout Φr Φv Φz quench xs w₀ (k + d)).1 =
        varStepRollout Φr (fun j ↦ xs (k + j)) (varStepRollout Φz xs w₀ k) d ∧
      (postStepQuenchRollout Φr Φv Φz quench xs w₀ (k + d)).2.1 =
        varStepRollout Φv (fun j ↦ xs (k + j)) (varStepRollout Φz xs w₀ k) d := by
  induction d with
  | zero => exact ⟨hk_fst, hk_snd⟩
  | succ j ih =>
    obtain ⟨ih_fst, ih_snd⟩ := ih (fun m hm ↦ hno m (Nat.lt_succ_of_lt hm))
    have hnot := postStepQuenchRollout_of_not_quench Φr Φv Φz quench xs w₀ (k + j)
      (hno j (Nat.lt_succ_self j))
    rw [Nat.add_assoc] at *
    rw [hnot]
    exact ⟨by simp [ih_fst], by simp [ih_snd]⟩

private lemma postStepQuenchRollout_eq_ref_of_zero_or_quench (Φr Φv Φz : ℝ → ℝ → X → X)
    (quench : ℕ → X → X → Bool) (xs : ℕ → ℝ) (w₀ : X) {k : ℕ}
    (hk_quench : k = 0 ∨
      ∃ k₀, k = k₀ + 1 ∧
        quench (k₀ + 1)
          (Φr (xs k₀) (xs (k₀ + 1) - xs k₀)
            (postStepQuenchRollout Φr Φv Φz quench xs w₀ k₀).1)
          (varStepRollout Φz xs w₀ (k₀ + 1)) = true) :
    (postStepQuenchRollout Φr Φv Φz quench xs w₀ k).1 = varStepRollout Φz xs w₀ k ∧
      (postStepQuenchRollout Φr Φv Φz quench xs w₀ k).2.1 = varStepRollout Φz xs w₀ k := by
  rcases hk_quench with rfl | ⟨k₀, rfl, hq⟩
  · exact ⟨rfl, rfl⟩
  · exact postStepQuenchRollout_eq_ref_of_quench Φr Φv Φz quench xs w₀ k₀ hq

/-- **Inter-quench trajectory coincidence (`.1`)**: if `k ≤ n`, `quench` resets at step `k`
(or `k = 0`), and `quench` does not fire on any step `m` with `k < m ≤ n`, then the first
component at index `n` equals the unquenched `Φr`-rollout restarted from `varStepRollout Φz xs w₀ k`
for `n - k` steps. -/
theorem postStepQuenchRollout_interQuench_eq (Φr Φv Φz : ℝ → ℝ → X → X)
    (quench : ℕ → X → X → Bool) (xs : ℕ → ℝ) (w₀ : X) {k n : ℕ} (hk_le : k ≤ n)
    (hk_quench : k = 0 ∨
      ∃ k₀, k = k₀ + 1 ∧
        quench (k₀ + 1)
          (Φr (xs k₀) (xs (k₀ + 1) - xs k₀)
            (postStepQuenchRollout Φr Φv Φz quench xs w₀ k₀).1)
          (varStepRollout Φz xs w₀ (k₀ + 1)) = true)
    (hno : ∀ m, k < m → m ≤ n →
      quench m
        (Φr (xs (m - 1)) (xs m - xs (m - 1))
          (postStepQuenchRollout Φr Φv Φz quench xs w₀ (m - 1)).1)
        (varStepRollout Φz xs w₀ m) = false) :
    (postStepQuenchRollout Φr Φv Φz quench xs w₀ n).1 =
      varStepRollout Φr (fun j ↦ xs (k + j)) (varStepRollout Φz xs w₀ k) (n - k) := by
  obtain ⟨hk_fst, hk_snd⟩ := postStepQuenchRollout_eq_ref_of_zero_or_quench Φr Φv Φz quench xs w₀
    hk_quench
  have haux := postStepQuenchRollout_interQuench_aux Φr Φv Φz quench xs w₀ k hk_fst hk_snd (n - k)
    fun j hj ↦ by
      have hm_gt : k < k + j + 1 := by omega
      have hm_le : k + j + 1 ≤ n := by omega
      simpa [Nat.add_sub_cancel] using hno (k + j + 1) hm_gt hm_le
  simpa [Nat.add_sub_of_le hk_le] using haux.1

/-- **Inter-quench trajectory coincidence (`.2.1`)**: under the same hypotheses as
`postStepQuenchRollout_interQuench_eq`, the second component at index `n` equals the unquenched
`Φv`-rollout restarted from `varStepRollout Φz xs w₀ k` for `n - k` steps. -/
theorem postStepQuenchRollout_interQuench_snd_fst_eq (Φr Φv Φz : ℝ → ℝ → X → X)
    (quench : ℕ → X → X → Bool) (xs : ℕ → ℝ) (w₀ : X) {k n : ℕ} (hk_le : k ≤ n)
    (hk_quench : k = 0 ∨
      ∃ k₀, k = k₀ + 1 ∧
        quench (k₀ + 1)
          (Φr (xs k₀) (xs (k₀ + 1) - xs k₀)
            (postStepQuenchRollout Φr Φv Φz quench xs w₀ k₀).1)
          (varStepRollout Φz xs w₀ (k₀ + 1)) = true)
    (hno : ∀ m, k < m → m ≤ n →
      quench m
        (Φr (xs (m - 1)) (xs m - xs (m - 1))
          (postStepQuenchRollout Φr Φv Φz quench xs w₀ (m - 1)).1)
        (varStepRollout Φz xs w₀ m) = false) :
    (postStepQuenchRollout Φr Φv Φz quench xs w₀ n).2.1 =
      varStepRollout Φv (fun j ↦ xs (k + j)) (varStepRollout Φz xs w₀ k) (n - k) := by
  obtain ⟨hk_fst, hk_snd⟩ := postStepQuenchRollout_eq_ref_of_zero_or_quench Φr Φv Φz quench xs w₀
    hk_quench
  have haux := postStepQuenchRollout_interQuench_aux Φr Φv Φz quench xs w₀ k hk_fst hk_snd (n - k)
    fun j hj ↦ by
      have hm_gt : k < k + j + 1 := by omega
      have hm_le : k + j + 1 ≤ n := by omega
      simpa [Nat.add_sub_cancel] using hno (k + j + 1) hm_gt hm_le
  simpa [Nat.add_sub_of_le hk_le] using haux.2

/-- Total propagator evaluation count `3 * n` of the post-step selective quenching algorithm over
`n` time steps (always 3 evaluations per step). -/
def postStepEvalCount (n : ℕ) : ℕ := 3 * n

/-- Definitional unfolding of `postStepEvalCount`. -/
lemma postStepEvalCount_def (n : ℕ) : postStepEvalCount n = 3 * n := rfl

/-- Evaluation formula for `postStepEvalCount`. -/
@[simp, grind =] lemma postStepEvalCount_apply (n : ℕ) : postStepEvalCount n = 3 * n := rfl

/-- Total propagator evaluation count of the pre-step selective quenching algorithm over `n` time
steps, charging `5` evaluations on steps where quenching fires and `3` evaluations otherwise. -/
def preStepEvalCount (Φr Φv Φz : ℝ → ℝ → X → X) (quench : ℕ → X → X → Bool)
    (xs : ℕ → ℝ) (w₀ : X) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    preStepEvalCount Φr Φv Φz quench xs w₀ n +
      if quench n (preStepQuenchRollout Φr Φv Φz quench xs w₀ n).1
          (preStepQuenchRollout Φr Φv Φz quench xs w₀ n).2.2 then 5 else 3

/-- Definitional unfolding of `preStepEvalCount`. -/
lemma preStepEvalCount_def (Φr Φv Φz : ℝ → ℝ → X → X) (quench : ℕ → X → X → Bool)
    (xs : ℕ → ℝ) (w₀ : X) (n : ℕ) :
    preStepEvalCount Φr Φv Φz quench xs w₀ n = match n with
      | 0 => 0
      | m + 1 =>
        preStepEvalCount Φr Φv Φz quench xs w₀ m +
          if quench m (preStepQuenchRollout Φr Φv Φz quench xs w₀ m).1
              (preStepQuenchRollout Φr Φv Φz quench xs w₀ m).2.2 then 5 else 3 := by
  cases n <;> rfl

/-- At `n = 0`, `preStepEvalCount` vanishes. -/
@[simp, grind =] lemma preStepEvalCount_zero (Φr Φv Φz : ℝ → ℝ → X → X)
    (quench : ℕ → X → X → Bool) (xs : ℕ → ℝ) (w₀ : X) :
    preStepEvalCount Φr Φv Φz quench xs w₀ 0 = 0 := rfl

/-- Recursive step `n + 1` of `preStepEvalCount`. -/
@[simp, grind =] lemma preStepEvalCount_succ (Φr Φv Φz : ℝ → ℝ → X → X)
    (quench : ℕ → X → X → Bool) (xs : ℕ → ℝ) (w₀ : X) (n : ℕ) :
    preStepEvalCount Φr Φv Φz quench xs w₀ (n + 1) =
      preStepEvalCount Φr Φv Φz quench xs w₀ n +
        if quench n (preStepQuenchRollout Φr Φv Φz quench xs w₀ n).1
            (preStepQuenchRollout Φr Φv Φz quench xs w₀ n).2.2 then 5 else 3 := rfl

/-- Post-step selective quenching never performs more propagator evaluations than pre-step
selective quenching. -/
theorem postStepEvalCount_le_preStepEvalCount (Φr Φv Φz : ℝ → ℝ → X → X)
    (quench : ℕ → X → X → Bool) (xs : ℕ → ℝ) (w₀ : X) (n : ℕ) :
    postStepEvalCount n ≤ preStepEvalCount Φr Φv Φz quench xs w₀ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [postStepEvalCount_apply, preStepEvalCount_succ]
    split_ifs <;> simp only [postStepEvalCount_apply] at ih <;> omega

/-- Whenever at least one pre-step quench fires at some index `k < n`, post-step selective
quenching uses strictly fewer propagator evaluations than pre-step selective quenching. -/
theorem postStepEvalCount_lt_preStepEvalCount_of_exists_quench (Φr Φv Φz : ℝ → ℝ → X → X)
    (quench : ℕ → X → X → Bool) (xs : ℕ → ℝ) (w₀ : X) (n : ℕ)
    (hquench : ∃ k < n, quench k (preStepQuenchRollout Φr Φv Φz quench xs w₀ k).1
      (preStepQuenchRollout Φr Φv Φz quench xs w₀ k).2.2 = true) :
    postStepEvalCount n < preStepEvalCount Φr Φv Φz quench xs w₀ n := by
  induction n with
  | zero =>
    obtain ⟨k, hk, _⟩ := hquench
    exact absurd hk (Nat.not_lt_zero k)
  | succ m ih =>
    obtain ⟨k, hk, hqk⟩ := hquench
    rw [postStepEvalCount_apply, preStepEvalCount_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk_lt | rfl
    · have ihm := ih ⟨k, hk_lt, hqk⟩
      simp only [postStepEvalCount_apply] at ihm
      split_ifs <;> omega
    · have hle := postStepEvalCount_le_preStepEvalCount Φr Φv Φz quench xs w₀ k
      simp only [postStepEvalCount_apply] at hle
      simp only [hqk, ↓reduceIte]
      omega

end SelectiveQuenching

/-! ### 3. Selective Quenching Error Bounds and Concrete Threshold Criteria -/

section SelectiveQuenchingNormed

variable {X : Type*} [NormedAddCommGroup X]

/-- **General threshold error bound (`.1`)**: if `0 ≤ B z` for all `z` and `quench k r z = false`
guarantees `‖r - z‖ ≤ B z`, then the post-step quenched first component stays within
`B (varStepRollout Φz xs w₀ n)` of the reference rollout and hence within
`B (varStepRollout Φz xs w₀ n) + ‖varStepRollout Φz xs w₀ n - y (xs n)‖` of `y (xs n)`. -/
theorem norm_postStepQuenchRollout_sub_le_of_bound (Φr Φv Φz : ℝ → ℝ → X → X)
    (quench : ℕ → X → X → Bool) (xs : ℕ → ℝ) (w₀ : X) (y : ℝ → X) (B : X → ℝ)
    (hB : ∀ z : X, 0 ≤ B z)
    (hquench : ∀ k : ℕ, ∀ r z : X, quench k r z = false → ‖r - z‖ ≤ B z) (n : ℕ) :
    ‖(postStepQuenchRollout Φr Φv Φz quench xs w₀ n).1 - y (xs n)‖ ≤
      B (varStepRollout Φz xs w₀ n) + ‖varStepRollout Φz xs w₀ n - y (xs n)‖ := by
  cases n with
  | zero =>
    simp only [postStepQuenchRollout_zero, varStepRollout_zero]
    linarith [hB w₀]
  | succ m =>
    let r' := Φr (xs m) (xs (m + 1) - xs m) (postStepQuenchRollout Φr Φv Φz quench xs w₀ m).1
    let z' := varStepRollout Φz xs w₀ (m + 1)
    by_cases hq : quench (m + 1) r' z' = true
    · obtain ⟨h1, _⟩ := postStepQuenchRollout_eq_ref_of_quench Φr Φv Φz quench xs w₀ m hq
      rw [h1]
      linarith [hB z']
    · have hq_false : quench (m + 1) r' z' = false := Bool.eq_false_iff.mpr hq
      have hstep := postStepQuenchRollout_of_not_quench Φr Φv Φz quench xs w₀ m hq_false
      have hfst : (postStepQuenchRollout Φr Φv Φz quench xs w₀ (m + 1)).1 = r' := by
        rw [hstep]
      have hdiff : ‖r' - z'‖ ≤ B z' := hquench (m + 1) r' z' hq_false
      rw [hfst]
      calc
        ‖r' - y (xs (m + 1))‖
            = ‖(r' - z') + (z' - y (xs (m + 1)))‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖r' - z'‖ + ‖z' - y (xs (m + 1))‖ := norm_add_le _ _
        _ ≤ B z' + ‖z' - y (xs (m + 1))‖ := add_le_add hdiff le_rfl

/-- **General threshold error bound (`.2.1`)**: if `0 ≤ B z` for all `z` and `quench = false`
additionally guarantees `‖Φv x h s.2.1 - Φz x h s.2.2‖ ≤ B (Φz x h s.2.2)`, then the post-step
quenched second component satisfies the same `B z + ‖z - y (xs n)‖` global error bound. -/
theorem norm_postStepQuenchRollout_snd_fst_sub_le_of_bound (Φr Φv Φz : ℝ → ℝ → X → X)
    (quench : ℕ → X → X → Bool) (xs : ℕ → ℝ) (w₀ : X) (y : ℝ → X) (B : X → ℝ)
    (hB : ∀ z : X, 0 ≤ B z)
    (hquench : ∀ k : ℕ, ∀ s : X × X × X, ∀ x h : ℝ,
      quench k (Φr x h s.1) (Φz x h s.2.2) = false →
        ‖Φv x h s.2.1 - Φz x h s.2.2‖ ≤ B (Φz x h s.2.2)) (n : ℕ) :
    ‖(postStepQuenchRollout Φr Φv Φz quench xs w₀ n).2.1 - y (xs n)‖ ≤
      B (varStepRollout Φz xs w₀ n) + ‖varStepRollout Φz xs w₀ n - y (xs n)‖ := by
  cases n with
  | zero =>
    simp only [postStepQuenchRollout_zero, varStepRollout_zero]
    linarith [hB w₀]
  | succ m =>
    let s := postStepQuenchRollout Φr Φv Φz quench xs w₀ m
    let r' := Φr (xs m) (xs (m + 1) - xs m) s.1
    let v' := Φv (xs m) (xs (m + 1) - xs m) s.2.1
    let z' := varStepRollout Φz xs w₀ (m + 1)
    by_cases hq : quench (m + 1) r' z' = true
    · obtain ⟨_, h2⟩ := postStepQuenchRollout_eq_ref_of_quench Φr Φv Φz quench xs w₀ m hq
      rw [h2]
      linarith [hB z']
    · have hq_false : quench (m + 1) r' z' = false := Bool.eq_false_iff.mpr hq
      have hstep := postStepQuenchRollout_of_not_quench Φr Φv Φz quench xs w₀ m hq_false
      have hsnd : (postStepQuenchRollout Φr Φv Φz quench xs w₀ (m + 1)).2.1 = v' := by
        rw [hstep]
      have hz_eq : Φz (xs m) (xs (m + 1) - xs m) s.2.2 = z' := by
        rw [show s.2.2 = varStepRollout Φz xs w₀ m from
          postStepQuenchRollout_snd_snd Φr Φv Φz quench xs w₀ m]
        rfl
      have hq_step : quench (m + 1) (Φr (xs m) (xs (m + 1) - xs m) s.1)
          (Φz (xs m) (xs (m + 1) - xs m) s.2.2) = false := by
        simpa [r', hz_eq] using hq_false
      have hdiff : ‖v' - z'‖ ≤ B z' := by
        simpa [v', hz_eq] using hquench (m + 1) s (xs m) (xs (m + 1) - xs m) hq_step
      rw [hsnd]
      calc
        ‖v' - y (xs (m + 1))‖
            = ‖(v' - z') + (z' - y (xs (m + 1)))‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖v' - z'‖ + ‖z' - y (xs (m + 1))‖ := norm_add_le _ _
        _ ≤ B z' + ‖z' - y (xs (m + 1))‖ := add_le_add hdiff le_rfl

/-- Absolute selective quenching criterion firing whenever `tol < ‖r - z‖`. -/
noncomputable def absQuench (tol : ℝ) (_ : ℕ) (r z : X) : Bool := by
  classical exact decide (tol < ‖r - z‖)

/-- Definitional unfolding of `absQuench`. -/
lemma absQuench_def (tol : ℝ) (k : ℕ) (r z : X) :
    absQuench tol k r z = @decide (tol < ‖r - z‖) (Classical.propDecidable _) := rfl

/-- Characterization of when `absQuench` triggers (`= true`). -/
@[simp, grind =] lemma absQuench_eq_true (tol : ℝ) (k : ℕ) (r z : X) :
    absQuench tol k r z = true ↔ tol < ‖r - z‖ := by
  classical simp [absQuench]

/-- Characterization of when `absQuench` does not trigger (`= false`). -/
@[simp, grind =] lemma absQuench_eq_false (tol : ℝ) (k : ℕ) (r z : X) :
    absQuench tol k r z = false ↔ ‖r - z‖ ≤ tol := by
  classical simp [absQuench]

/-- Mixed absolute-relative selective quenching criterion firing whenever
`tol * max 1 ‖z‖ < ‖r - z‖`. -/
noncomputable def mixedQuench (tol : ℝ) (_ : ℕ) (r z : X) : Bool := by
  classical exact decide (tol * max 1 ‖z‖ < ‖r - z‖)

/-- Definitional unfolding of `mixedQuench`. -/
lemma mixedQuench_def (tol : ℝ) (k : ℕ) (r z : X) :
    mixedQuench tol k r z = @decide (tol * max 1 ‖z‖ < ‖r - z‖) (Classical.propDecidable _) := rfl

/-- Characterization of when `mixedQuench` triggers (`= true`). -/
@[simp, grind =] lemma mixedQuench_eq_true (tol : ℝ) (k : ℕ) (r z : X) :
    mixedQuench tol k r z = true ↔ tol * max 1 ‖z‖ < ‖r - z‖ := by
  classical simp [mixedQuench]

/-- Characterization of when `mixedQuench` does not trigger (`= false`). -/
@[simp, grind =] lemma mixedQuench_eq_false (tol : ℝ) (k : ℕ) (r z : X) :
    mixedQuench tol k r z = false ↔ ‖r - z‖ ≤ tol * max 1 ‖z‖ := by
  classical simp [mixedQuench]

/-- Reference-error decomposition for post-step selective quenching under `absQuench tol`
(`0 ≤ tol`). -/
theorem norm_postStepQuenchRollout_absQuench_sub_le (Φr Φv Φz : ℝ → ℝ → X → X)
    (xs : ℕ → ℝ) (w₀ : X) (y : ℝ → X) {tol : ℝ} (htol : 0 ≤ tol) (n : ℕ) :
    ‖(postStepQuenchRollout Φr Φv Φz (absQuench tol) xs w₀ n).1 - y (xs n)‖ ≤
      tol + ‖varStepRollout Φz xs w₀ n - y (xs n)‖ :=
  norm_postStepQuenchRollout_sub_le_of_bound Φr Φv Φz (absQuench tol) xs w₀ y (fun _ ↦ tol)
    (fun _ ↦ htol) (fun k r z hq ↦ (absQuench_eq_false tol k r z).mp hq) n

/-- Global error bound for post-step selective quenching under `absQuench tol` (`0 ≤ tol`),
combining the absolute quench tolerance with the variable-step Grönwall bound on `Φz`. -/
theorem norm_postStepQuenchRollout_absQuench_le {Φr Φv Φz : ℝ → ℝ → X → X} {y : ℝ → X}
    {xs : ℕ → ℝ} {tol hmax Λ C_loc : ℝ} {p n : ℕ} (w₀ : X)
    (htol : 0 ≤ tol)
    (hh_nonneg : ∀ m < n, 0 ≤ xs (m + 1) - xs m)
    (hh_le : ∀ m < n, xs (m + 1) - xs m ≤ hmax)
    (hΛ : 0 ≤ Λ) (hC : 0 ≤ C_loc)
    (hstab : ∀ m < n, ∀ u v : X,
      ‖Φz (xs m) (xs (m + 1) - xs m) u - Φz (xs m) (xs (m + 1) - xs m) v‖ ≤
        (1 + (xs (m + 1) - xs m) * Λ) * ‖u - v‖)
    (hloc : ∀ m < n,
      ‖Φz (xs m) (xs (m + 1) - xs m) (y (xs m)) - y (xs (m + 1))‖ ≤
        C_loc * (xs (m + 1) - xs m) ^ (p + 1)) :
    ‖(postStepQuenchRollout Φr Φv Φz (absQuench tol) xs w₀ n).1 - y (xs n)‖ ≤
      tol + Real.exp (Λ * (xs n - xs 0)) * ‖w₀ - y (xs 0)‖ +
        C_loc * hmax ^ p * gronwallEnvelope Λ (xs n - xs 0) := by
  have h1 := norm_postStepQuenchRollout_absQuench_sub_le Φr Φv Φz xs w₀ y htol n
  have h2 := norm_varStepRollout_sub_le_exp w₀ hh_nonneg hh_le hΛ hC hstab hloc
  linarith

/-- Reference-error decomposition for post-step selective quenching under `mixedQuench tol`
(`0 ≤ tol`). -/
theorem norm_postStepQuenchRollout_mixedQuench_sub_le (Φr Φv Φz : ℝ → ℝ → X → X)
    (xs : ℕ → ℝ) (w₀ : X) (y : ℝ → X) {tol : ℝ} (htol : 0 ≤ tol) (n : ℕ) :
    ‖(postStepQuenchRollout Φr Φv Φz (mixedQuench tol) xs w₀ n).1 - y (xs n)‖ ≤
      tol * max 1 ‖varStepRollout Φz xs w₀ n‖ + ‖varStepRollout Φz xs w₀ n - y (xs n)‖ :=
  norm_postStepQuenchRollout_sub_le_of_bound Φr Φv Φz (mixedQuench tol) xs w₀ y
    (fun z ↦ tol * max 1 ‖z‖) (fun _ ↦ mul_nonneg htol (le_trans zero_le_one (le_max_left _ _)))
    (fun k r z hq ↦ (mixedQuench_eq_false tol k r z).mp hq) n

/-- Global error bound for post-step selective quenching under `mixedQuench tol` (`0 ≤ tol`),
bounding the error purely in terms of `tol`, `y (xs n)`, and the variable-step Grönwall envelope of
the reference integrator `Φz`. -/
theorem norm_postStepQuenchRollout_mixedQuench_le {Φr Φv Φz : ℝ → ℝ → X → X} {y : ℝ → X}
    {xs : ℕ → ℝ} {tol hmax Λ C_loc : ℝ} {p n : ℕ} (w₀ : X)
    (htol : 0 ≤ tol)
    (hh_nonneg : ∀ m < n, 0 ≤ xs (m + 1) - xs m)
    (hh_le : ∀ m < n, xs (m + 1) - xs m ≤ hmax)
    (hΛ : 0 ≤ Λ) (hC : 0 ≤ C_loc)
    (hstab : ∀ m < n, ∀ u v : X,
      ‖Φz (xs m) (xs (m + 1) - xs m) u - Φz (xs m) (xs (m + 1) - xs m) v‖ ≤
        (1 + (xs (m + 1) - xs m) * Λ) * ‖u - v‖)
    (hloc : ∀ m < n,
      ‖Φz (xs m) (xs (m + 1) - xs m) (y (xs m)) - y (xs (m + 1))‖ ≤
        C_loc * (xs (m + 1) - xs m) ^ (p + 1)) :
    ‖(postStepQuenchRollout Φr Φv Φz (mixedQuench tol) xs w₀ n).1 - y (xs n)‖ ≤
      tol * max 1 ‖y (xs n)‖ +
        (1 + tol) *
          (Real.exp (Λ * (xs n - xs 0)) * ‖w₀ - y (xs 0)‖ +
            C_loc * hmax ^ p * gronwallEnvelope Λ (xs n - xs 0)) := by
  let E := Real.exp (Λ * (xs n - xs 0)) * ‖w₀ - y (xs 0)‖ +
    C_loc * hmax ^ p * gronwallEnvelope Λ (xs n - xs 0)
  have hE_nonneg : 0 ≤ E := by
    cases n with
    | zero => simp [E, gronwallEnvelope_zero_right]
    | succ m =>
      have hhmax : 0 ≤ hmax :=
        (hh_nonneg 0 (Nat.succ_pos m)).trans (hh_le 0 (Nat.succ_pos m))
      have hxs : 0 ≤ xs (m + 1) - xs 0 := by
        rw [← sum_Ico_sub_eq xs (Nat.zero_le (m + 1))]
        exact Finset.sum_nonneg fun k hk ↦ hh_nonneg k (Finset.mem_Ico.mp hk).2
      exact add_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
        (mul_nonneg (mul_nonneg hC (pow_nonneg hhmax p)) (gronwallEnvelope_nonneg hΛ hxs))
  have href := norm_varStepRollout_sub_le_exp w₀ hh_nonneg hh_le hΛ hC hstab hloc
  have h1 := norm_postStepQuenchRollout_mixedQuench_sub_le Φr Φv Φz xs w₀ y htol n
  have hnorm_z : ‖varStepRollout Φz xs w₀ n‖ ≤ ‖y (xs n)‖ + E := by
    calc
      ‖varStepRollout Φz xs w₀ n‖
          = ‖(varStepRollout Φz xs w₀ n - y (xs n)) + y (xs n)‖ := by rw [sub_add_cancel]
      _ ≤ ‖varStepRollout Φz xs w₀ n - y (xs n)‖ + ‖y (xs n)‖ := norm_add_le _ _
      _ ≤ E + ‖y (xs n)‖ := add_le_add href le_rfl
      _ = ‖y (xs n)‖ + E := add_comm _ _
  have hmax_le : max 1 ‖varStepRollout Φz xs w₀ n‖ ≤ max 1 ‖y (xs n)‖ + E :=
    max_le (le_add_of_le_of_nonneg (le_max_left _ _) hE_nonneg)
      (hnorm_z.trans (add_le_add (le_max_right _ _) le_rfl))
  calc
    ‖(postStepQuenchRollout Φr Φv Φz (mixedQuench tol) xs w₀ n).1 - y (xs n)‖
        ≤ tol * max 1 ‖varStepRollout Φz xs w₀ n‖ + ‖varStepRollout Φz xs w₀ n - y (xs n)‖ := h1
    _ ≤ tol * (max 1 ‖y (xs n)‖ + E) + E :=
        add_le_add (mul_le_mul_of_nonneg_left hmax_le htol) href
    _ = tol * max 1 ‖y (xs n)‖ + (1 + tol) * E := by ring

end SelectiveQuenchingNormed

/-! ### 4. Separation and Non-Vacuity Witnesses on Nontrivial Normed Spaces -/

section Witnesses

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X]

/-- **Exponential divergence vs. selective quenching separation witness**: on every nontrivial
real normed space `X`, there exist propagators `Φr, Φv, Φz`, a mesh `xs`, and an initial state
`w₀` such that the unquenched `Φr`-rollout grows exponentially with exact discrepancy
`((2 : ℝ) ^ n - 1) / 4` (exceeding `1` for every `n ≥ 3`), while `postStepQuenchRollout` with
`absQuench (1 / 2)` stays within `1 / 2` of the reference trajectory at all steps and uses strictly
fewer evaluations than `preStepQuenchRollout` by step `3`. -/
theorem exists_unquenched_gt_and_postStepQuench_le :
    ∃ (Φr Φv Φz : ℝ → ℝ → X → X) (xs : ℕ → ℝ) (w₀ : X),
      (∀ n : ℕ,
        ‖varStepRollout Φr xs w₀ n - varStepRollout Φz xs w₀ n‖ = ((2 : ℝ) ^ n - 1) / 4) ∧
      (∀ n : ℕ, 3 ≤ n →
        1 < ‖varStepRollout Φr xs w₀ n - varStepRollout Φz xs w₀ n‖) ∧
      (∀ n : ℕ,
        ‖(postStepQuenchRollout Φr Φv Φz (absQuench (1 / 2)) xs w₀ n).1 -
          varStepRollout Φz xs w₀ n‖ ≤ 1 / 2) ∧
      postStepEvalCount 3 < preStepEvalCount Φr Φv Φz (absQuench (1 / 2)) xs w₀ 3 := by
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : X)
  have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀
  let v₀ : X := (1 / (4 * ‖u₀‖)) • u₀
  have hv₀_norm : ‖v₀‖ = 1 / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  let Φr : ℝ → ℝ → X → X := fun _ _ r ↦ (2 : ℝ) • r + v₀
  let Φz : ℝ → ℝ → X → X := fun _ _ z ↦ z
  let xs : ℕ → ℝ := fun n ↦ (n : ℝ)
  have hz_zero : ∀ n : ℕ, varStepRollout Φz xs 0 n = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih => rw [varStepRollout_succ]; dsimp [Φz]; exact ih
  have hr_eq : ∀ n : ℕ, varStepRollout Φr xs 0 n = (((2 : ℝ) ^ n - 1)) • v₀ := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [varStepRollout_succ]
      dsimp [Φr]
      rw [ih, smul_smul]
      nth_rw 2 [← one_smul ℝ v₀]
      rw [← add_smul, pow_succ']
      congr 1
      ring
  refine ⟨Φr, Φr, Φz, xs, 0, ?_, ?_, ?_, ?_⟩
  · intro n
    rw [hz_zero, sub_zero, hr_eq, norm_smul, Real.norm_eq_abs, hv₀_norm]
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    rw [abs_of_nonneg (sub_nonneg.mpr hpow)]
    ring
  · intro n hn
    rw [hz_zero, sub_zero, hr_eq, norm_smul, Real.norm_eq_abs, hv₀_norm]
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hpow8 : (8 : ℝ) ≤ (2 : ℝ) ^ n := by
      have h23 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      rw [h23]
      exact pow_le_pow_right₀ (by norm_num) hn
    rw [abs_of_nonneg (sub_nonneg.mpr hpow1)]
    linarith
  · intro n
    have hbound := norm_postStepQuenchRollout_absQuench_sub_le Φr Φr Φz xs 0 (fun _ ↦ 0)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) n
    simpa [hz_zero] using hbound
  · refine postStepEvalCount_lt_preStepEvalCount_of_exists_quench Φr Φr Φz (absQuench (1 / 2))
      xs 0 3 ⟨2, by omega, ?_⟩
    have hpre0 : preStepQuenchRollout Φr Φr Φz (absQuench (1 / 2)) xs 0 0 = (0, 0, 0) := rfl
    have hq0 : absQuench (1 / 2) 0 (0 : X) 0 = false := by
      rw [absQuench_eq_false, sub_self, norm_zero]
      norm_num
    have hpre1 : preStepQuenchRollout Φr Φr Φz (absQuench (1 / 2)) xs 0 1 = (v₀, v₀, 0) := by
      rw [preStepQuenchRollout_succ, hpre0, preStepQuenchStep_apply, hq0]
      simp [Φr, Φz]
    have hq1 : absQuench (1 / 2) 1 v₀ 0 = false := by
      rw [absQuench_eq_false, sub_zero, hv₀_norm]
      norm_num
    have hpre2 :
        preStepQuenchRollout Φr Φr Φz (absQuench (1 / 2)) xs 0 2 =
          ((3 : ℝ) • v₀, (3 : ℝ) • v₀, 0) := by
      rw [preStepQuenchRollout_succ, hpre1, preStepQuenchStep_apply, hq1]
      simp [Φr, Φz]
      module
    rw [hpre2, absQuench_eq_true, sub_zero, norm_smul, Real.norm_eq_abs, hv₀_norm]
    norm_num

end Witnesses

end NumericalAnalysis
