module

public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection

/-!
# Consensus Averaging Contraction and Simplex-Normalization Sensitivity

Discrete-time multi-agent consensus averaging on agent-by-criterion score matrices `E → C → ℝ`,
exact linear-algebraic bridge to `Matrix.consensusProjMatrix`, closed-form column-mean invariance
and geometric contraction laws, root-mean-square dispersion contraction, and simplex
row-normalization invariance versus row-sum heterogeneity failure.

## Main declarations

* `Matrix.agentColMean`, `Matrix.consensusStep`, `Matrix.consensusIter`,
  `Matrix.consensusStep_col_eq_sub_consensusProjMatrix`,
  `Matrix.consensusIter_col_eq_sub_consensusProjMatrix`.
* `Matrix.agentColMean_consensusStep`, `Matrix.agentColMean_consensusIter`,
  `Matrix.consensusIter_sub_agentColMean`, `Matrix.consensusIter_eq_pow_mul_add`,
  `Matrix.consensusIter_sub_consensusIter`, `Matrix.consensusIter_lt_consensusIter_iff`,
  `Matrix.consensusIter_le_consensusIter_iff`.
* `Matrix.rawRoleDiff`, `Matrix.rawRoleDiff_eq_mul_sub_agentColMean`,
  `Matrix.rawRoleDiff_consensusIter`, `Matrix.rawRoleDiff_consensusIter_pos_iff`.
* `Matrix.rmsDispersion`, `Matrix.rmsDispersion_nonneg`, `Matrix.rmsDispersion_eq_zero_iff`,
  `Matrix.rmsDispersion_eq_zero_iff_col_const`,
  `Matrix.sum_sub_agentColMean_sq_eq_dotProduct_consensusProjMatrix`,
  `Matrix.rmsDispersion_eq_sqrt_sum_consensusProjMatrix`,
  `Matrix.rmsDispersion_consensusStep`, `Matrix.rmsDispersion_consensusIter`,
  `Matrix.rmsDispersion_consensusStep_lt`, `Matrix.rmsDispersion_consensusIter_lt`,
  `Matrix.rmsDispersion_consensusIter_antitone`, `Matrix.rmsDispersion_consensusIter_strictAnti`.
* `Matrix.rowNormalize`, `Matrix.rowNormalize_nonneg`, `Matrix.sum_rowNormalize_eq_one`,
  `Matrix.rowNormalize_le_one`, `Matrix.normRoleDiff`,
  `Matrix.sum_consensusStep_eq`, `Matrix.sum_consensusIter_eq`,
  `Matrix.rowNormalize_consensusStep`, `Matrix.rowNormalize_consensusIter`,
  `Matrix.rowNormalize_consensusIter_lt_iff`, `Matrix.rowNormalize_consensusIter_le_iff`,
  `Matrix.normRoleDiff_consensusIter`, `Matrix.normRoleDiff_consensusIter_pos_iff`,
  `Matrix.rmsDispersion_rowNormalize_consensusIter`.
* `Matrix.rowNormalize_consensusIter_order_flip_fin_three`,
  `Matrix.normRoleDiff_consensusIter_sign_reversal_fin_three`.
-/

public section

namespace Matrix

/-! ### 1. Discrete Consensus Averaging Dynamics -/

section ConsensusAveraging

variable {E C : Type*} [Fintype E]

/-- Column mean `(∑ e, x e c) / card E` of an agent-by-criterion score table `x : E → C → ℝ`
(`0` on an empty agent type `E`). -/
@[expose] noncomputable def agentColMean (x : E → C → ℝ) (c : C) : ℝ :=
  (∑ e, x e c) / (Fintype.card E : ℝ)

theorem agentColMean_def (x : E → C → ℝ) :
    agentColMean x = fun c ↦ (∑ e, x e c) / (Fintype.card E : ℝ) := rfl

@[simp, grind =] theorem agentColMean_apply (x : E → C → ℝ) (c : C) :
    agentColMean x c = (∑ e, x e c) / (Fintype.card E : ℝ) := rfl

/-- On a nonempty agent type `E`, the column mean of an agent-independent table `fun _ ↦ v`
equals `v c`. -/
theorem agentColMean_const [Nonempty E] (v : C → ℝ) (c : C) :
    agentColMean (fun _ : E ↦ v) c = v c := by
  have hne : (Fintype.card E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hne]

/-- One discrete consensus averaging step with coupling parameter `α`:
`x e c ↦ (1 - α) * x e c + α * agentColMean x c`. -/
@[expose] noncomputable def consensusStep (α : ℝ) (x : E → C → ℝ) (e : E) (c : C) : ℝ :=
  (1 - α) * x e c + α * agentColMean x c

theorem consensusStep_def (α : ℝ) (x : E → C → ℝ) :
    consensusStep α x = fun e c ↦ (1 - α) * x e c + α * agentColMean x c := rfl

@[simp, grind =] theorem consensusStep_apply (α : ℝ) (x : E → C → ℝ) (e : E) (c : C) :
    consensusStep α x e c = (1 - α) * x e c + α * agentColMean x c := rfl

/-- At coupling `α = 0`, `consensusStep 0` is the identity map. -/
theorem consensusStep_zero (x : E → C → ℝ) : consensusStep 0 x = x := by
  funext e c; simp

/-- At coupling `α = 1`, `consensusStep 1` replaces every row by the column means. -/
theorem consensusStep_one (x : E → C → ℝ) :
    consensusStep 1 x = fun _ c ↦ agentColMean x c := by
  funext e c; simp

/-- Iterated discrete consensus averaging: `consensusIter α x r` applies `consensusStep α`
`r` times to the initial score table `x`. -/
@[expose] noncomputable def consensusIter (α : ℝ) (x : E → C → ℝ) : ℕ → E → C → ℝ
  | 0 => x
  | r + 1 => consensusStep α (consensusIter α x r)

@[simp, grind =] theorem consensusIter_zero (α : ℝ) (x : E → C → ℝ) :
    consensusIter α x 0 = x := rfl

@[simp, grind =] theorem consensusIter_succ (α : ℝ) (x : E → C → ℝ) (r : ℕ) :
    consensusIter α x (r + 1) = consensusStep α (consensusIter α x r) := rfl

theorem consensusIter_def (α : ℝ) (x : E → C → ℝ) (r : ℕ) :
    consensusIter α x r = (consensusStep α)^[r] x := by
  induction r with
  | zero => rfl
  | succ r ih => rw [consensusIter_succ, ih, Function.iterate_succ_apply']

/-- Exact linear-algebraic bridge between `consensusStep` and `Matrix.consensusProjMatrix`:
each column updates by subtracting `α` times its centering projection. -/
theorem consensusStep_col_eq_sub_consensusProjMatrix [DecidableEq E]
    (α : ℝ) (x : E → C → ℝ) (c : C) :
    (fun e ↦ consensusStep α x e c) =
      (fun e ↦ x e c) - α • (consensusProjMatrix E *ᵥ fun e ↦ x e c) := by
  funext e
  simp only [consensusStep_apply, agentColMean_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    consensusProjMatrix_mulVec_apply]
  ring

/-! ### 2. Closed-Form Invariance, Contraction, and Raw Role Differentiation -/

/-- Column means are invariant under every consensus averaging step. -/
theorem agentColMean_consensusStep (α : ℝ) (x : E → C → ℝ) (c : C) :
    agentColMean (consensusStep α x) c = agentColMean x c := by
  cases isEmpty_or_nonempty E with
  | inl _ => simp
  | inr _ =>
    have hne : (Fintype.card E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [agentColMean_apply, consensusStep_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hne]
    ring

/-- Column means are invariant across arbitrarily many consensus averaging rounds. -/
theorem agentColMean_consensusIter (α : ℝ) (x : E → C → ℝ) (r : ℕ) (c : C) :
    agentColMean (consensusIter α x r) c = agentColMean x c := by
  induction r with
  | zero => rfl
  | succ r ih => rw [consensusIter_succ, agentColMean_consensusStep, ih]

/-- One consensus step contracts every agent's deviation from the column mean by `1 - α`. -/
theorem consensusStep_sub_agentColMean (α : ℝ) (x : E → C → ℝ) (e : E) (c : C) :
    consensusStep α x e c - agentColMean x c = (1 - α) * (x e c - agentColMean x c) := by
  simp only [consensusStep_apply]; ring

/-- After `r` consensus rounds, every agent's deviation from the column mean scales by
`(1 - α) ^ r`. -/
theorem consensusIter_sub_agentColMean (α : ℝ) (x : E → C → ℝ) (r : ℕ) (e : E) (c : C) :
    consensusIter α x r e c - agentColMean x c = (1 - α) ^ r * (x e c - agentColMean x c) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [consensusIter_succ, ← agentColMean_consensusIter α x r c,
      consensusStep_sub_agentColMean, agentColMean_consensusIter, ih, pow_succ']
    ring

/-- Closed-form affine combination for `consensusIter α x r e c`. -/
theorem consensusIter_eq_pow_mul_add (α : ℝ) (x : E → C → ℝ) (r : ℕ) (e : E) (c : C) :
    consensusIter α x r e c = (1 - α) ^ r * x e c + (1 - (1 - α) ^ r) * agentColMean x c := by
  linarith [consensusIter_sub_agentColMean α x r e c]

/-- Iterated bridge to `Matrix.consensusProjMatrix`: `r` rounds subtract
`(1 - (1 - α) ^ r)` times the centering projection of each column. -/
theorem consensusIter_col_eq_sub_consensusProjMatrix [DecidableEq E]
    (α : ℝ) (x : E → C → ℝ) (r : ℕ) (c : C) :
    (fun e ↦ consensusIter α x r e c) =
      (fun e ↦ x e c) - (1 - (1 - α) ^ r) • (consensusProjMatrix E *ᵥ fun e ↦ x e c) := by
  funext e
  rw [consensusIter_eq_pow_mul_add]
  simp only [agentColMean_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    consensusProjMatrix_mulVec_apply]
  ring

/-- Pairwise differences between agents in a fixed column contract by `(1 - α) ^ r`. -/
theorem consensusIter_sub_consensusIter (α : ℝ) (x : E → C → ℝ) (r : ℕ) (e₁ e₂ : E) (c : C) :
    consensusIter α x r e₁ c - consensusIter α x r e₂ c = (1 - α) ^ r * (x e₁ c - x e₂ c) := by
  linarith [consensusIter_sub_agentColMean α x r e₁ c, consensusIter_sub_agentColMean α x r e₂ c]

/-- Whenever `α < 1`, discrete consensus averaging strictly preserves pairwise column orderings. -/
theorem consensusIter_lt_consensusIter_iff {α : ℝ} (hα : α < 1) (x : E → C → ℝ) (r : ℕ)
    (e₁ e₂ : E) (c : C) :
    consensusIter α x r e₁ c < consensusIter α x r e₂ c ↔ x e₁ c < x e₂ c := by
  have hpos : 0 < (1 - α) ^ r := pow_pos (sub_pos.mpr hα) r
  rw [← sub_pos, ← sub_pos (b := x e₁ c), consensusIter_sub_consensusIter]
  exact mul_pos_iff_of_pos_left hpos

/-- Whenever `α < 1`, discrete consensus averaging preserves weak pairwise column orderings. -/
theorem consensusIter_le_consensusIter_iff {α : ℝ} (hα : α < 1) (x : E → C → ℝ) (r : ℕ)
    (e₁ e₂ : E) (c : C) :
    consensusIter α x r e₁ c ≤ consensusIter α x r e₂ c ↔ x e₁ c ≤ x e₂ c := by
  have hpos : 0 < (1 - α) ^ r := pow_pos (sub_pos.mpr hα) r
  rw [← sub_nonneg, ← sub_nonneg (b := x e₁ c), consensusIter_sub_consensusIter]
  exact mul_nonneg_iff_of_pos_left hpos

/-- Raw role-differentiation score of agent `e` on its assigned criterion `role e`: its own score
minus the average score of all other agents on `role e` (`x e (role e)` when `card E ≤ 1`). -/
@[expose]
noncomputable def rawRoleDiff [DecidableEq E] (x : E → C → ℝ) (role : E → C) (e : E) : ℝ :=
  x e (role e) - (∑ e' ∈ Finset.univ.erase e, x e' (role e)) / ((Fintype.card E - 1 : ℕ) : ℝ)

theorem rawRoleDiff_def [DecidableEq E] (x : E → C → ℝ) (role : E → C) :
    rawRoleDiff x role = fun e ↦
      x e (role e) - (∑ e' ∈ Finset.univ.erase e, x e' (role e)) /
        ((Fintype.card E - 1 : ℕ) : ℝ) := rfl

@[simp, grind =] theorem rawRoleDiff_apply [DecidableEq E] (x : E → C → ℝ) (role : E → C) (e : E) :
    rawRoleDiff x role e =
      x e (role e) - (∑ e' ∈ Finset.univ.erase e, x e' (role e)) /
        ((Fintype.card E - 1 : ℕ) : ℝ) := rfl

/-- When `1 < card E`, `rawRoleDiff x role e` equals `card E / (card E - 1)` times agent `e`'s
deviation from the column mean on `role e`. -/
theorem rawRoleDiff_eq_mul_sub_agentColMean [DecidableEq E] (hcard : 1 < Fintype.card E)
    (x : E → C → ℝ) (role : E → C) (e : E) :
    rawRoleDiff x role e =
      ((Fintype.card E : ℝ) / ((Fintype.card E - 1 : ℕ) : ℝ)) *
        (x e (role e) - agentColMean x (role e)) := by
  have hN0 : (Fintype.card E : ℝ) ≠ 0 := by positivity
  have hN1 : ((Fintype.card E - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((Fintype.card E - 1 : ℕ) : ℝ) = (Fintype.card E : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have herase : ∑ e' ∈ Finset.univ.erase e, x e' (role e) = (∑ e', x e' (role e)) - x e (role e) :=
    eq_sub_of_add_eq (Finset.sum_erase_add Finset.univ (fun e' ↦ x e' (role e)) (Finset.mem_univ e))
  rw [rawRoleDiff_apply, agentColMean_apply, herase]
  field_simp [hN0, hN1]
  rw [hcast]
  ring

/-- When `1 < card E`, raw role differentiation contracts geometrically by `(1 - α) ^ r` under
consensus averaging. -/
theorem rawRoleDiff_consensusIter [DecidableEq E] (hcard : 1 < Fintype.card E)
    (α : ℝ) (x : E → C → ℝ) (role : E → C) (r : ℕ) (e : E) :
    rawRoleDiff (consensusIter α x r) role e = (1 - α) ^ r * rawRoleDiff x role e := by
  rw [rawRoleDiff_eq_mul_sub_agentColMean hcard, rawRoleDiff_eq_mul_sub_agentColMean hcard,
    agentColMean_consensusIter, consensusIter_sub_agentColMean]
  ring

/-- When `1 < card E` and `α < 1`, strict positivity of raw role differentiation is invariant
under consensus averaging. -/
theorem rawRoleDiff_consensusIter_pos_iff [DecidableEq E] (hcard : 1 < Fintype.card E)
    {α : ℝ} (hα : α < 1) (x : E → C → ℝ) (role : E → C) (r : ℕ) (e : E) :
    0 < rawRoleDiff (consensusIter α x r) role e ↔ 0 < rawRoleDiff x role e := by
  rw [rawRoleDiff_consensusIter hcard]
  exact mul_pos_iff_of_pos_left (pow_pos (sub_pos.mpr hα) r)

end ConsensusAveraging

/-! ### 3. Root-Mean-Square Dispersion and Exponential Contraction -/

section Dispersion

variable {E C : Type*} [Fintype E]

/-- Quadratic-form bridge to `Matrix.consensusProjMatrix`: the column sum of squared mean
deviations equals `x(·, c) ⬝ᵥ (Π *ᵥ x(·, c))`. -/
theorem sum_sub_agentColMean_sq_eq_dotProduct_consensusProjMatrix [DecidableEq E]
    (x : E → C → ℝ) (c : C) :
    ∑ e, (x e c - agentColMean x c) ^ 2 =
      (fun e ↦ x e c) ⬝ᵥ (consensusProjMatrix E *ᵥ fun e ↦ x e c) := by
  simpa [agentColMean_apply] using (dotProduct_consensusProjMatrix_mulVec (fun e ↦ x e c)).symm

variable [Fintype C]

/-- Root-mean-square across-agent dispersion of an agent-by-criterion table `x : E → C → ℝ`
(`0` if either `E` or `C` is empty). -/
@[expose] noncomputable def rmsDispersion (x : E → C → ℝ) : ℝ :=
  Real.sqrt ((∑ e, ∑ c, (x e c - agentColMean x c) ^ 2) /
    ((Fintype.card E * Fintype.card C : ℕ) : ℝ))

theorem rmsDispersion_def (x : E → C → ℝ) :
    rmsDispersion x =
      Real.sqrt ((∑ e, ∑ c, (x e c - agentColMean x c) ^ 2) /
        ((Fintype.card E * Fintype.card C : ℕ) : ℝ)) := rfl

/-- Root-mean-square dispersion is always nonnegative. -/
theorem rmsDispersion_nonneg (x : E → C → ℝ) : 0 ≤ rmsDispersion x := Real.sqrt_nonneg _

/-- Squared root-mean-square dispersion equals the mean squared deviation from column means. -/
theorem rmsDispersion_sq (x : E → C → ℝ) :
    rmsDispersion x ^ 2 =
      (∑ e, ∑ c, (x e c - agentColMean x c) ^ 2) / ((Fintype.card E * Fintype.card C : ℕ) : ℝ) := by
  rw [rmsDispersion_def]
  exact Real.sq_sqrt (div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _))

/-- Root-mean-square dispersion vanishes if and only if every entry equals its column mean. -/
theorem rmsDispersion_eq_zero_iff (x : E → C → ℝ) :
    rmsDispersion x = 0 ↔ ∀ e c, x e c = agentColMean x c := by
  cases isEmpty_or_nonempty E with
  | inl _ => simp [rmsDispersion_def]
  | inr _ =>
    cases isEmpty_or_nonempty C with
    | inl _ => simp [rmsDispersion_def]
    | inr _ =>
      have hden : (0 : ℝ) < ((Fintype.card E * Fintype.card C : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
      have hsum_nn : 0 ≤ ∑ e, ∑ c, (x e c - agentColMean x c) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [rmsDispersion_def, Real.sqrt_eq_zero (div_nonneg hsum_nn hden.le),
        div_eq_zero_iff, or_iff_left hden.ne',
        Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
      constructor
      · intro h e c
        have hc := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
          (h e (Finset.mem_univ e)) c (Finset.mem_univ c)
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hc)
      · intro h e _
        exact Finset.sum_eq_zero fun c _ ↦ by rw [h e c, sub_self, zero_pow two_ne_zero]

/-- Root-mean-square dispersion vanishes if and only if every column is constant across agents. -/
theorem rmsDispersion_eq_zero_iff_col_const (x : E → C → ℝ) :
    rmsDispersion x = 0 ↔ ∀ c e₁ e₂, x e₁ c = x e₂ c := by
  rw [rmsDispersion_eq_zero_iff]
  refine ⟨fun h c e₁ e₂ ↦ (h e₁ c).trans (h e₂ c).symm, fun h e c ↦ ?_⟩
  have : Nonempty E := ⟨e⟩
  have hcol : (fun e' ↦ x e' c) = fun _ ↦ x e c := funext fun e' ↦ h c e' e
  have hne : (Fintype.card E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [agentColMean_apply, hcol, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hne]

/-- `rmsDispersion` expressed directly in terms of `Matrix.consensusProjMatrix`. -/
theorem rmsDispersion_eq_sqrt_sum_consensusProjMatrix [DecidableEq E] (x : E → C → ℝ) :
    rmsDispersion x =
      Real.sqrt ((∑ c, (fun e ↦ x e c) ⬝ᵥ (consensusProjMatrix E *ᵥ fun e ↦ x e c)) /
        ((Fintype.card E * Fintype.card C : ℕ) : ℝ)) := by
  rw [rmsDispersion_def, Finset.sum_comm]
  congr 2
  exact Finset.sum_congr rfl fun c _ ↦ sum_sub_agentColMean_sq_eq_dotProduct_consensusProjMatrix x c

/-- Exact dispersion contraction after `r` consensus averaging rounds:
`rmsDispersion (consensusIter α x r) = |1 - α| ^ r * rmsDispersion x`. -/
theorem rmsDispersion_consensusIter (α : ℝ) (x : E → C → ℝ) (r : ℕ) :
    rmsDispersion (consensusIter α x r) = |1 - α| ^ r * rmsDispersion x := by
  have hsum :
      ∑ e, ∑ c, (consensusIter α x r e c - agentColMean (consensusIter α x r) c) ^ 2 =
        ((1 - α) ^ r) ^ 2 * ∑ e, ∑ c, (x e c - agentColMean x c) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [agentColMean_consensusIter, consensusIter_sub_agentColMean, mul_pow]
  rw [rmsDispersion_def, rmsDispersion_def, hsum, mul_div_assoc,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_pow]

/-- One consensus step multiplies `rmsDispersion` by `|1 - α|`. -/
theorem rmsDispersion_consensusStep (α : ℝ) (x : E → C → ℝ) :
    rmsDispersion (consensusStep α x) = |1 - α| * rmsDispersion x := by
  simpa using rmsDispersion_consensusIter α x 1

/-- When `0 < α < 2` and `0 < rmsDispersion x`, one consensus step strictly decreases
`rmsDispersion`. -/
theorem rmsDispersion_consensusStep_lt {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {x : E → C → ℝ}
    (hx : 0 < rmsDispersion x) :
    rmsDispersion (consensusStep α x) < rmsDispersion x := by
  rw [rmsDispersion_consensusStep]
  exact mul_lt_of_lt_one_left hx (abs_lt.mpr ⟨by linarith, by linarith⟩)

/-- When `0 < α < 2`, `0 < rmsDispersion x`, and `0 < r`, `r` consensus rounds strictly decrease
`rmsDispersion`. -/
theorem rmsDispersion_consensusIter_lt {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {x : E → C → ℝ}
    (hx : 0 < rmsDispersion x) {r : ℕ} (hr : 0 < r) :
    rmsDispersion (consensusIter α x r) < rmsDispersion x := by
  rw [rmsDispersion_consensusIter]
  have hlt : |1 - α| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  exact mul_lt_of_lt_one_left hx (pow_lt_one₀ (abs_nonneg _) hlt hr.ne')

/-- For `0 ≤ α ≤ 2`, `rmsDispersion (consensusIter α x r)` is antitone in the round count `r`. -/
theorem rmsDispersion_consensusIter_antitone {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2)
    (x : E → C → ℝ) :
    Antitone (fun r ↦ rmsDispersion (consensusIter α x r)) := by
  intro r s hrs
  dsimp only
  rw [rmsDispersion_consensusIter, rmsDispersion_consensusIter]
  have hle : |1 - α| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (abs_nonneg _) hle hrs)
    (rmsDispersion_nonneg x)

/-- For `0 < α < 2` with `α ≠ 1` and `0 < rmsDispersion x`, `rmsDispersion (consensusIter α x r)`
is strictly antitone in `r`. -/
theorem rmsDispersion_consensusIter_strictAnti {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1)
    {x : E → C → ℝ} (hx : 0 < rmsDispersion x) :
    StrictAnti (fun r ↦ rmsDispersion (consensusIter α x r)) := by
  intro r s hrs
  dsimp only
  rw [rmsDispersion_consensusIter, rmsDispersion_consensusIter]
  have hpos : 0 < |1 - α| := abs_pos.mpr (sub_ne_zero.mpr hα1.symm)
  have hlt : |1 - α| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  exact mul_lt_mul_of_pos_right (pow_lt_pow_right_of_lt_one₀ hpos hlt hrs) hx

end Dispersion

/-! ### 4. Simplex Row-Normalization and Equal-Row-Sum Invariance -/

section RowNormalization

variable {E C : Type*} [Fintype C]

/-- Simplex row-normalization `x e c / ∑ c', x e c'` of an agent-by-criterion table
(`0` on a row summing to `0`). -/
@[expose] noncomputable def rowNormalize (x : E → C → ℝ) (e : E) (c : C) : ℝ :=
  x e c / ∑ c', x e c'

theorem rowNormalize_def (x : E → C → ℝ) :
    rowNormalize x = fun e c ↦ x e c / ∑ c', x e c' := rfl

@[simp, grind =] theorem rowNormalize_apply (x : E → C → ℝ) (e : E) (c : C) :
    rowNormalize x e c = x e c / ∑ c', x e c' := rfl

/-- Nonnegative rows remain nonnegative after simplex row-normalization. -/
theorem rowNormalize_nonneg {x : E → C → ℝ} {e : E} {c : C} (hx : ∀ c', 0 ≤ x e c') :
    0 ≤ rowNormalize x e c :=
  div_nonneg (hx c) (Finset.sum_nonneg fun c' _ ↦ hx c')

/-- Every row with nonzero sum normalizes to sum `1`. -/
theorem sum_rowNormalize_eq_one {x : E → C → ℝ} {e : E} (hsum : ∑ c, x e c ≠ 0) :
    ∑ c, rowNormalize x e c = 1 := by
  simp only [rowNormalize_apply, ← Finset.sum_div, div_self hsum]

/-- Every entry of a nonnegative row is at most `1` after simplex row-normalization. -/
theorem rowNormalize_le_one {x : E → C → ℝ} {e : E} (hx : ∀ c', 0 ≤ x e c') (c : C) :
    rowNormalize x e c ≤ 1 := by
  rw [rowNormalize_apply]
  have hsum_nn : 0 ≤ ∑ c', x e c' := Finset.sum_nonneg fun c' _ ↦ hx c'
  rcases hsum_nn.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one hpos).mpr
      (Finset.single_le_sum (fun c' _ ↦ hx c') (Finset.mem_univ c))

/-- Simplex-normalized role-differentiation score: `rawRoleDiff` evaluated on `rowNormalize x`. -/
@[expose]
noncomputable def normRoleDiff [Fintype E] [DecidableEq E] (x : E → C → ℝ) (role : E → C)
    (e : E) : ℝ :=
  rawRoleDiff (rowNormalize x) role e

theorem normRoleDiff_def [Fintype E] [DecidableEq E] (x : E → C → ℝ) (role : E → C) :
    normRoleDiff x role = rawRoleDiff (rowNormalize x) role := rfl

@[simp, grind =] theorem normRoleDiff_apply [Fintype E] [DecidableEq E] (x : E → C → ℝ)
    (role : E → C) (e : E) :
    normRoleDiff x role e = rawRoleDiff (rowNormalize x) role e := rfl

variable [Fintype E]

/-- If every agent row initially sums to a common total `T`, then one consensus averaging step
preserves every row sum `T`. -/
theorem sum_consensusStep_eq {x : E → C → ℝ} {T : ℝ} (hsum : ∀ e, ∑ c, x e c = T)
    (α : ℝ) (e : E) :
    ∑ c, consensusStep α x e c = T := by
  have : Nonempty E := ⟨e⟩
  have hne : (Fintype.card E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmean : ∑ c, agentColMean x c = T := by
    simp only [agentColMean_apply, ← Finset.sum_div]
    rw [Finset.sum_comm]
    simp only [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hne]
  simp only [consensusStep_apply, Finset.sum_add_distrib, ← Finset.mul_sum, hsum e, hmean]
  ring

/-- Equal row sums `T` are invariant across arbitrarily many consensus averaging rounds. -/
theorem sum_consensusIter_eq {x : E → C → ℝ} {T : ℝ} (hsum : ∀ e, ∑ c, x e c = T)
    (α : ℝ) (r : ℕ) (e : E) :
    ∑ c, consensusIter α x r e c = T := by
  induction r generalizing e with
  | zero => exact hsum e
  | succ r ih => exact sum_consensusStep_eq ih α e

/-- Under equal row sums `∀ e, ∑ c, x e c = T`, simplex row-normalization commutes with a
consensus averaging step. -/
theorem rowNormalize_consensusStep {x : E → C → ℝ} {T : ℝ} (hsum : ∀ e, ∑ c, x e c = T)
    (α : ℝ) :
    rowNormalize (consensusStep α x) = consensusStep α (rowNormalize x) := by
  funext e c
  have hmean : agentColMean (rowNormalize x) c = agentColMean x c / T := by
    simp only [agentColMean_apply, rowNormalize_apply, hsum, ← Finset.sum_div, div_right_comm]
  rw [rowNormalize_apply, sum_consensusStep_eq hsum α e, consensusStep_apply,
    consensusStep_apply, hmean, rowNormalize_apply, hsum e]
  ring

/-- Under equal row sums `∀ e, ∑ c, x e c = T`, simplex row-normalization commutes with `r`
rounds of consensus averaging. -/
theorem rowNormalize_consensusIter {x : E → C → ℝ} {T : ℝ} (hsum : ∀ e, ∑ c, x e c = T)
    (α : ℝ) (r : ℕ) :
    rowNormalize (consensusIter α x r) = consensusIter α (rowNormalize x) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [consensusIter_succ, consensusIter_succ, ← ih]
    exact rowNormalize_consensusStep (sum_consensusIter_eq hsum α r) α

/-- Under equal row sums and `α < 1`, consensus averaging strictly preserves normalized pairwise
column orderings. -/
theorem rowNormalize_consensusIter_lt_iff {x : E → C → ℝ} {T : ℝ} (hsum : ∀ e, ∑ c, x e c = T)
    {α : ℝ} (hα : α < 1) (r : ℕ) (e₁ e₂ : E) (c : C) :
    rowNormalize (consensusIter α x r) e₁ c < rowNormalize (consensusIter α x r) e₂ c ↔
      rowNormalize x e₁ c < rowNormalize x e₂ c := by
  rw [rowNormalize_consensusIter hsum]
  exact consensusIter_lt_consensusIter_iff hα (rowNormalize x) r e₁ e₂ c

/-- Under equal row sums and `α < 1`, consensus averaging preserves weak normalized pairwise
column orderings. -/
theorem rowNormalize_consensusIter_le_iff {x : E → C → ℝ} {T : ℝ} (hsum : ∀ e, ∑ c, x e c = T)
    {α : ℝ} (hα : α < 1) (r : ℕ) (e₁ e₂ : E) (c : C) :
    rowNormalize (consensusIter α x r) e₁ c ≤ rowNormalize (consensusIter α x r) e₂ c ↔
      rowNormalize x e₁ c ≤ rowNormalize x e₂ c := by
  rw [rowNormalize_consensusIter hsum]
  exact consensusIter_le_consensusIter_iff hα (rowNormalize x) r e₁ e₂ c

/-- Under positive equal row sums `0 < T` and `α < 1`, normalized post-consensus ordering agrees
with the initial raw column ordering. -/
theorem rowNormalize_consensusIter_lt_raw_iff {x : E → C → ℝ} {T : ℝ} (hT : 0 < T)
    (hsum : ∀ e, ∑ c, x e c = T) {α : ℝ} (hα : α < 1) (r : ℕ) (e₁ e₂ : E) (c : C) :
    rowNormalize (consensusIter α x r) e₁ c < rowNormalize (consensusIter α x r) e₂ c ↔
      x e₁ c < x e₂ c := by
  rw [rowNormalize_consensusIter_lt_iff hsum hα, rowNormalize_apply, rowNormalize_apply,
    hsum e₁, hsum e₂, div_lt_div_iff_of_pos_right hT]

/-- Under equal row sums and `1 < card E`, normalized role differentiation contracts geometrically
by `(1 - α) ^ r`. -/
theorem normRoleDiff_consensusIter [DecidableEq E] (hcard : 1 < Fintype.card E)
    {x : E → C → ℝ} {T : ℝ} (hsum : ∀ e, ∑ c, x e c = T)
    (α : ℝ) (role : E → C) (r : ℕ) (e : E) :
    normRoleDiff (consensusIter α x r) role e = (1 - α) ^ r * normRoleDiff x role e := by
  rw [normRoleDiff_apply, normRoleDiff_apply, rowNormalize_consensusIter hsum]
  exact rawRoleDiff_consensusIter hcard α (rowNormalize x) role r e

/-- Under equal row sums, `1 < card E`, and `α < 1`, strict positivity of normalized role
differentiation is invariant under consensus averaging. -/
theorem normRoleDiff_consensusIter_pos_iff [DecidableEq E] (hcard : 1 < Fintype.card E)
    {x : E → C → ℝ} {T : ℝ} (hsum : ∀ e, ∑ c, x e c = T)
    {α : ℝ} (hα : α < 1) (role : E → C) (r : ℕ) (e : E) :
    0 < normRoleDiff (consensusIter α x r) role e ↔ 0 < normRoleDiff x role e := by
  rw [normRoleDiff_consensusIter hcard hsum]
  exact mul_pos_iff_of_pos_left (pow_pos (sub_pos.mpr hα) r)

/-- Under equal row sums, the root-mean-square dispersion of the row-normalized table contracts
exponentially by `|1 - α| ^ r`. -/
theorem rmsDispersion_rowNormalize_consensusIter {x : E → C → ℝ} {T : ℝ}
    (hsum : ∀ e, ∑ c, x e c = T) (α : ℝ) (r : ℕ) :
    rmsDispersion (rowNormalize (consensusIter α x r)) =
      |1 - α| ^ r * rmsDispersion (rowNormalize x) := by
  rw [rowNormalize_consensusIter hsum]
  exact rmsDispersion_consensusIter α (rowNormalize x) r

end RowNormalization

/-! ### 5. Row-Sum Heterogeneity Counterexamples -/

section Counterexamples

/-- Sharp counterexample on `Fin 3 × Fin 3` (`α = 7 / 20`, `r = 3`) showing that without equal
row sums, simplex row-normalization can reverse a strict pairwise ordering even when both raw and
initially normalized scores agree (`x 1 0 < x 0 0` and `rowNormalize x 1 0 < rowNormalize x 0 0`,
yet `rowNormalize (consensusIter (7 / 20) x 3) 0 0 <`
`rowNormalize (consensusIter (7 / 20) x 3) 1 0`). -/
theorem rowNormalize_consensusIter_order_flip_fin_three :
    let x : Fin 3 → Fin 3 → ℝ := ![![2, 2, 1], ![1, 1, 1], ![6, 1, 1]]
    x 1 0 < x 0 0 ∧
      rowNormalize x 1 0 < rowNormalize x 0 0 ∧
      rowNormalize (consensusIter (7 / 20) x 3) 0 0 <
        rowNormalize (consensusIter (7 / 20) x 3) 1 0 := by
  intro x
  refine ⟨by simp [x], ?_, ?_⟩
  · simp only [rowNormalize_apply, Fin.sum_univ_three, x, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  · simp only [rowNormalize_apply, Fin.sum_univ_three, consensusIter_eq_pow_mul_add,
      agentColMean_apply]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num

/-- Sharp counterexample on `Fin 3 × Fin 3` (`α = 7 / 20`, `r = 3`, `role = id`) showing that
without equal row sums, consensus averaging followed by simplex row-normalization can reverse the
sign of role differentiation: all three agents initially satisfy `0 < normRoleDiff x id e` and
agent `0` strictly dominates both peers in raw score on column `0`, yet
`normRoleDiff (consensusIter (7 / 20) x 3) id 0 < 0`. -/
theorem normRoleDiff_consensusIter_sign_reversal_fin_three :
    let x : Fin 3 → Fin 3 → ℝ := ![![4, 9, 4], ![1, 4, 1], ![3, 1, 6]]
    (∀ e : Fin 3, 0 < normRoleDiff x id e) ∧
      x 1 0 < x 0 0 ∧
      x 2 0 < x 0 0 ∧
      normRoleDiff (consensusIter (7 / 20) x 3) id 0 < 0 := by
  intro x
  refine ⟨fun e ↦ ?_, by simp [x], ?_, ?_⟩
  · fin_cases e <;>
      (simp only [normRoleDiff_apply, rawRoleDiff_apply,
        Finset.sum_erase_eq_sub (Finset.mem_univ _), Fintype.card_fin, id_eq, Fin.sum_univ_three,
        rowNormalize_apply, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val];
        norm_num)
  · simp only [x, Matrix.cons_val_zero, Matrix.cons_val]
    norm_num
  · rw [normRoleDiff_apply, rawRoleDiff_apply,
      Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin 3))]
    simp only [Fintype.card_fin, id_eq, Fin.sum_univ_three, rowNormalize_apply,
      consensusIter_eq_pow_mul_add, agentColMean_apply]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num

end Counterexamples

end Matrix
