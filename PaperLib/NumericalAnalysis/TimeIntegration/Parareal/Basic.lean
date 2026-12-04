module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Parareal Time-Parallel Integration and Convergence Bounds

Reusable abstract theory of the Lions–Maday–Turinici Parareal parallel-in-time
predictor-corrector iteration, establishing finite-step exactness with the sequential fine
trajectory (`n ≤ k`), the Gander–Vandewalle / Bal bivariate error recursion and superlinear-to-exact
finite-horizon bounds (`k ≥ N`), Banach/normed-group convergence estimates under coarse/fine local
truncation and coarse-propagator defect-Lipschitz hypotheses, substepped fine-grid specializations,
and concrete scalar exponential-decay and hypothesis-sharpness witnesses on `ℝ`.

## Main declarations

- `NumericalAnalysis.fineIterate`, `NumericalAnalysis.substepPropagator`: sequential time-stepping
  rollout of a step-indexed fine propagator `F : ℕ → E → E` and `M`-substep composite coarse-step
  propagator on `[T_n, T_{n+1}]`.
- `NumericalAnalysis.pararealIterate`: Lions–Maday–Turinici Parareal predictor-corrector iteration
  `U_n^{(k)}` on `[AddCommGroup E]`, initialized by coarse rollout at `k = 0` and updated by
  `G n (U_n^{(k+1)}) + F n (U_n^{(k)}) - G n (U_n^{(k)})`.
- `NumericalAnalysis.pararealIterate_eq_fineIterate_of_le`,
  `NumericalAnalysis.pararealIterate_eq_of_fixedPt`,
  `NumericalAnalysis.pararealIterate_sub_fineIterate_succ`: exact finite-step termination
  `pararealIterate G F u₀ k n = fineIterate F u₀ n` for all `n ≤ k`, fixed-point consistency with
  `fineIterate`, and exact fine-reference defect recursion.
- `NumericalAnalysis.parareal_error_recursion_full_le`,
  `NumericalAnalysis.parareal_error_recursion_le`,
  `NumericalAnalysis.parareal_error_recursion_exp_le`: Gander–Vandewalle / Bal explicit binomial
  upper bound across all `(k, n)`, exact annihilation of the coarse initialization term for `n ≤ k`
  yielding `e k n ≤ n * (α + β) ^ (n - 1) * γ`, and uniform exponential horizon bound
  `T * exp ((C₁ + C₂ * T ^ p) * T) * C₃ * η`.
- `NumericalAnalysis.norm_pararealIterate_sub_fineIterate_le_pow`,
  `NumericalAnalysis.norm_pararealIterate_sub_le`,
  `NumericalAnalysis.norm_pararealIterate_sub_le_of_step_pow`,
  `NumericalAnalysis.norm_pararealIterate_sub_le_of_substep_pow`: pre-asymptotic (`k < n`)
  normed-group contraction toward `fineIterate` and Gander–Vandewalle / Bal finite-horizon global
  error bounds (`n ≤ N`, `n ≤ k`) against an exact reference trajectory `u`, including coarse-step
  `C_F * ΔT * Δt ^ q` and single-step `C_F * Δt ^ (q + 1)` hypotheses (with `M`-substep propagation
  from single fine substeps).
- `NumericalAnalysis.pararealIterate_expDecay_zero_error_pos`,
  `NumericalAnalysis.pararealIterate_expDecay_two_eq`,
  `NumericalAnalysis.exists_pararealIterate_lt_iter_error_pos`: concrete scalar `ℝ` witnesses for
  exponential decay (`G x = (1 + ΔT)⁻¹ * x`, `H x = exp (-ΔT) * x`, `F = H`, `N = 2`) and
  sharpness of the iteration-count hypothesis `n ≤ k`.
-/

namespace NumericalAnalysis

/-! ### 1. Sequential Fine Rollout, Substepping, and Parareal Predictor-Corrector Iteration -/

section IterationDefs

/-- Sequential rollout of a step-indexed propagator `F : ℕ → E → E` from initial state `u₀ : E`,
defined by `fineIterate F u₀ 0 = u₀` and `fineIterate F u₀ (n + 1) = F n (fineIterate F u₀ n)`. -/
@[expose]
public def fineIterate {E : Type*} (F : ℕ → E → E) (u₀ : E) : ℕ → E
  | 0 => u₀
  | n + 1 => F n (fineIterate F u₀ n)

/-- Definitional unfolding of `fineIterate`. -/
public lemma fineIterate_def {E : Type*} (F : ℕ → E → E) (u₀ : E) (n : ℕ) :
    fineIterate F u₀ n = Nat.rec u₀ (fun m acc ↦ F m acc) n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [fineIterate, ih]

@[simp, grind =]
public lemma fineIterate_zero {E : Type*} (F : ℕ → E → E) (u₀ : E) :
    fineIterate F u₀ 0 = u₀ := rfl

@[simp, grind =]
public lemma fineIterate_succ {E : Type*} (F : ℕ → E → E) (u₀ : E) (n : ℕ) :
    fineIterate F u₀ (n + 1) = F n (fineIterate F u₀ n) := rfl

/-- Pointwise congruence of `fineIterate` on the active steps `m < n`. -/
public theorem fineIterate_congr {E : Type*} {F₁ F₂ : ℕ → E → E} (u₀ : E) :
    ∀ {n : ℕ}, (∀ m < n, ∀ v, F₁ m v = F₂ m v) →
      fineIterate F₁ u₀ n = fineIterate F₂ u₀ n
  | 0, _ => rfl
  | n + 1, h => by
    rw [fineIterate_succ, fineIterate_succ,
      fineIterate_congr u₀ (fun m hm v ↦ h m (Nat.lt_succ_of_lt hm) v),
      h n (Nat.lt_succ_self n)]

/-- Rollout additivity of `fineIterate` across `a + b` steps. -/
public theorem fineIterate_add {E : Type*} (F : ℕ → E → E) (u₀ : E) (a b : ℕ) :
    fineIterate F u₀ (a + b) = fineIterate (fun j ↦ F (a + j)) (fineIterate F u₀ a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ, fineIterate_succ, fineIterate_succ, ih]

/-- For an autonomous propagator `fun _ ↦ φ`, `fineIterate` agrees with `φ^[n]`. -/
public theorem fineIterate_const {E : Type*} (φ : E → E) (u₀ : E) (n : ℕ) :
    fineIterate (fun _ ↦ φ) u₀ n = φ^[n] u₀ := by
  induction n with
  | zero => rfl
  | succ m ih => rw [fineIterate_succ, Function.iterate_succ_apply', ih]

/-- Composite coarse-step propagator advancing `M` fine substeps `F_sub (n * M + j)` (`0 ≤ j < M`)
across the `n`-th coarse subinterval `[T_n, T_{n+1}]`. -/
@[expose]
public def substepPropagator {E : Type*} (F_sub : ℕ → E → E) (M : ℕ) (n : ℕ) (v : E) : E :=
  fineIterate (fun j ↦ F_sub (n * M + j)) v M

/-- Definitional unfolding of `substepPropagator`. -/
public lemma substepPropagator_def {E : Type*} (F_sub : ℕ → E → E) (M n : ℕ) (v : E) :
    substepPropagator F_sub M n v = fineIterate (fun j ↦ F_sub (n * M + j)) v M := rfl

@[simp, grind =]
public lemma substepPropagator_zero {E : Type*} (F_sub : ℕ → E → E) (n : ℕ) (v : E) :
    substepPropagator F_sub 0 n v = v := rfl

/-- One-substep specialization `substepPropagator F_sub 1 n v = F_sub n v`. -/
@[simp, grind =]
public theorem substepPropagator_one {E : Type*} (F_sub : ℕ → E → E) (n : ℕ) (v : E) :
    substepPropagator F_sub 1 n v = F_sub n v := by
  simp [substepPropagator_def]

/-- Sequential rollout of `substepPropagator F_sub M` over `n` coarse steps coincides with `n * M`
sequential fine steps of `F_sub`. -/
public theorem fineIterate_substepPropagator {E : Type*} (F_sub : ℕ → E → E) (M : ℕ)
    (u₀ : E) (n : ℕ) :
    fineIterate (substepPropagator F_sub M) u₀ n = fineIterate F_sub u₀ (n * M) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fineIterate_succ, ih, Nat.succ_mul, fineIterate_add, substepPropagator_def]

/-- Lions–Maday–Turinici Parareal predictor-corrector iteration `pararealIterate G F u₀ k n` at
iteration index `k : ℕ` and coarse time step `n : ℕ`, initialized sequentially by coarse propagator
`G` at `k = 0` and updated at `k + 1` via parallel fine evaluations `F n (U_n^{(k)})` and
sequential coarse corrections `G n (U_n^{(k+1)}) - G n (U_n^{(k)})`. -/
@[expose]
public def pararealIterate {E : Type*} [AddCommGroup E] (G F : ℕ → E → E) (u₀ : E) : ℕ → ℕ → E
  | 0, 0 => u₀
  | 0, n + 1 => G n (pararealIterate G F u₀ 0 n)
  | _ + 1, 0 => u₀
  | k + 1, n + 1 =>
      G n (pararealIterate G F u₀ (k + 1) n) +
        F n (pararealIterate G F u₀ k n) -
        G n (pararealIterate G F u₀ k n)

/-- Definitional characterization of `pararealIterate` via coarse initialization at `k = 0` and
predictor-corrector step sweeps at `k + 1`. -/
public lemma pararealIterate_def {E : Type*} [AddCommGroup E] (G F : ℕ → E → E)
    (u₀ : E) (k n : ℕ) :
    pararealIterate G F u₀ k n =
      Nat.rec (fineIterate G u₀)
        (fun _ prev ↦ Nat.rec u₀ (fun m acc ↦ G m acc + F m (prev m) - G m (prev m))) k n := by
  induction k generalizing n with
  | zero =>
    induction n with
    | zero => rfl
    | succ m ih => simp [pararealIterate, ih]
  | succ k ihk =>
    induction n with
    | zero => rfl
    | succ m ihm => simp [pararealIterate, ihm, ihk m]

@[simp, grind =]
public lemma pararealIterate_zero_left {E : Type*} [AddCommGroup E] (G F : ℕ → E → E)
    (u₀ : E) (n : ℕ) :
    pararealIterate G F u₀ 0 n = fineIterate G u₀ n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [pararealIterate, ih]

@[simp, grind =]
public lemma pararealIterate_zero_right {E : Type*} [AddCommGroup E] (G F : ℕ → E → E)
    (u₀ : E) (k : ℕ) :
    pararealIterate G F u₀ k 0 = u₀ := by
  cases k <;> rfl

@[grind =]
public lemma pararealIterate_zero_succ {E : Type*} [AddCommGroup E] (G F : ℕ → E → E)
    (u₀ : E) (n : ℕ) :
    pararealIterate G F u₀ 0 (n + 1) = G n (pararealIterate G F u₀ 0 n) := rfl

@[grind =]
public lemma pararealIterate_succ_zero {E : Type*} [AddCommGroup E] (G F : ℕ → E → E)
    (u₀ : E) (k : ℕ) :
    pararealIterate G F u₀ (k + 1) 0 = u₀ := rfl

@[simp, grind =]
public lemma pararealIterate_succ_succ {E : Type*} [AddCommGroup E] (G F : ℕ → E → E) (u₀ : E)
    (k n : ℕ) :
    pararealIterate G F u₀ (k + 1) (n + 1) =
      G n (pararealIterate G F u₀ (k + 1) n) +
        F n (pararealIterate G F u₀ k n) -
        G n (pararealIterate G F u₀ k n) := rfl

/-- Pointwise congruence of `pararealIterate` on active coarse steps `m < n`. -/
public theorem pararealIterate_congr {E : Type*} [AddCommGroup E] {G₁ G₂ F₁ F₂ : ℕ → E → E}
    (u₀ : E) :
    ∀ (k : ℕ) {n : ℕ},
      (∀ m < n, ∀ v, G₁ m v = G₂ m v) →
      (∀ m < n, ∀ v, F₁ m v = F₂ m v) →
      pararealIterate G₁ F₁ u₀ k n = pararealIterate G₂ F₂ u₀ k n
  | 0, _, hG, _ => by
    rw [pararealIterate_zero_left, pararealIterate_zero_left]
    exact fineIterate_congr u₀ hG
  | _ + 1, 0, _, _ => rfl
  | k + 1, n + 1, hG, hF => by
    have hG' : ∀ m < n, ∀ v, G₁ m v = G₂ m v := fun m hm v ↦ hG m (Nat.lt_succ_of_lt hm) v
    have hF' : ∀ m < n, ∀ v, F₁ m v = F₂ m v := fun m hm v ↦ hF m (Nat.lt_succ_of_lt hm) v
    rw [pararealIterate_succ_succ, pararealIterate_succ_succ,
      pararealIterate_congr u₀ (k + 1) hG' hF',
      pararealIterate_congr u₀ k hG' hF',
      hG n (Nat.lt_succ_self n), hG n (Nat.lt_succ_self n), hF n (Nat.lt_succ_self n)]

end IterationDefs

/-! ### 2. Exact Finite-Step Termination and Fixed-Point Consistency -/

section Exactness

/-- **Parareal Finite-Step Exactness**: after `k` Parareal iterations, the coarse-grid values at all
steps `n ≤ k` coincide identically with the sequential fine trajectory `fineIterate F u₀ n`. -/
public theorem pararealIterate_eq_fineIterate_of_le {E : Type*} [AddCommGroup E]
    (G F : ℕ → E → E) (u₀ : E) {k n : ℕ} (hnk : n ≤ k) :
    pararealIterate G F u₀ k n = fineIterate F u₀ n := by
  induction n generalizing k with
  | zero => simp
  | succ m ih =>
    cases k with
    | zero => omega
    | succ j =>
      have hmj : m ≤ j := Nat.le_of_succ_le_succ hnk
      rw [pararealIterate_succ_succ, ih hmj, ih (Nat.le_succ_of_le hmj), fineIterate_succ]
      abel

/-- When the coarse and fine propagators agree (`G = F`), every Parareal iterate `k` coincides with
`fineIterate F u₀` at all steps `n`. -/
public theorem pararealIterate_self {E : Type*} [AddCommGroup E] (F : ℕ → E → E)
    (u₀ : E) (k n : ℕ) :
    pararealIterate F F u₀ k n = fineIterate F u₀ n := by
  induction k generalizing n with
  | zero => exact pararealIterate_zero_left F F u₀ n
  | succ k ihk =>
    induction n with
    | zero => simp
    | succ m ihm =>
      rw [pararealIterate_succ_succ, ihm, ihk m, fineIterate_succ]
      abel

/-- **Fixed-Point Consistency of Parareal**: if two consecutive Parareal sweeps agree across all
steps `m ≤ N`, then `pararealIterate G F u₀ k n = fineIterate F u₀ n` for every `n ≤ N`. -/
public theorem pararealIterate_eq_of_fixedPt {E : Type*} [AddCommGroup E]
    (G F : ℕ → E → E) (u₀ : E)
    {k N : ℕ} (hfix : ∀ m ≤ N, pararealIterate G F u₀ (k + 1) m = pararealIterate G F u₀ k m) :
    ∀ n ≤ N, pararealIterate G F u₀ k n = fineIterate F u₀ n := by
  intro n hnN
  induction n with
  | zero => simp
  | succ m ih =>
    have hmN : m ≤ N := Nat.le_of_succ_le hnN
    have hstep := hfix (m + 1) hnN
    rw [pararealIterate_succ_succ, hfix m hmN, add_sub_cancel_left] at hstep
    rw [← hstep, ih hmN, fineIterate_succ]

/-- Exact error identity comparing `pararealIterate G F u₀ (k + 1) (n + 1)` against the sequential
fine rollout `fineIterate F u₀ (n + 1)`. -/
public theorem pararealIterate_sub_fineIterate_succ {E : Type*} [AddCommGroup E]
    (G F : ℕ → E → E) (u₀ : E) (k n : ℕ) :
    pararealIterate G F u₀ (k + 1) (n + 1) - fineIterate F u₀ (n + 1) =
      (G n (pararealIterate G F u₀ (k + 1) n) - G n (pararealIterate G F u₀ k n)) +
        (F n (pararealIterate G F u₀ k n) - F n (fineIterate F u₀ n)) := by
  rw [pararealIterate_succ_succ, fineIterate_succ]
  abel

end Exactness

/-! ### 3. Gander–Vandewalle / Bal Bivariate Parareal Error Recursions -/

section ErrorRecursion

/-- **Full Gander–Vandewalle / Bal Bivariate Parareal Error Recursion Bound**: for any bivariate
error sequence `e : ℕ → ℕ → ℝ` vanishing at `n = 0`, satisfying the coarse initialization inequality
`e 0 (n + 1) ≤ α * e 0 n + δ` and the predictor-corrector inequality
`e (k + 1) (n + 1) ≤ α * e (k + 1) n + β * e k n + γ` with `1 ≤ α`, `0 ≤ β`, `0 ≤ γ`, and `0 ≤ δ`,
every `(k, n)` satisfies the explicit binomial majorant
`e k n ≤ (n.choose (k + 1) : ℝ) * α ^ (n - 1 - k) * β ^ k * δ + n * (α + β) ^ (n - 1) * γ`. -/
public theorem parareal_error_recursion_full_le {e : ℕ → ℕ → ℝ} {α β γ δ : ℝ}
    (he0 : ∀ k, e k 0 = 0)
    (hinit : ∀ n, e 0 (n + 1) ≤ α * e 0 n + δ)
    (hstep : ∀ k n, e (k + 1) (n + 1) ≤ α * e (k + 1) n + β * e k n + γ)
    (hα1 : 1 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (k n : ℕ) :
    e k n ≤ (Nat.choose n (k + 1) : ℝ) * α ^ (n - 1 - k) * β ^ k * δ +
      (n : ℝ) * (α + β) ^ (n - 1) * γ := by
  have hα0 : 0 ≤ α := zero_le_one.trans hα1
  have hαβ1 : 1 ≤ α + β := by linarith
  have hαβ0 : 0 ≤ α + β := by linarith
  induction k generalizing n with
  | zero =>
    induction n with
    | zero =>
      rw [he0 0]
      simp
    | succ m ih =>
      rcases m with _ | m
      · have h0 : e 0 1 ≤ δ := by simpa [he0 0] using hinit 0
        have hrhs :
            (Nat.choose (0 + 1) (0 + 1) : ℝ) * α ^ (0 + 1 - 1 - 0) * β ^ 0 * δ +
              ((0 + 1 : ℕ) : ℝ) * (α + β) ^ (0 + 1 - 1) * γ = δ + γ := by
          simp
        rw [hrhs]
        linarith
      · have hch1 : (Nat.choose (m + 1) 1 : ℝ) = ((m + 1 : ℕ) : ℝ) := by simp
        have hch2 : (Nat.choose (m + 2) 1 : ℝ) = ((m + 2 : ℕ) : ℝ) := by simp
        have ih' : e 0 (m + 1) ≤
            ((m + 1 : ℕ) : ℝ) * α ^ m * δ + ((m + 1 : ℕ) : ℝ) * (α + β) ^ m * γ := by
          simpa only [Nat.zero_add, hch1, Nat.add_sub_cancel, Nat.sub_zero, pow_zero, mul_one]
            using ih
        have hm_step := hinit (m + 1)
        have hpow_ge1 : 1 ≤ α ^ (m + 1) := one_le_pow₀ hα1
        have hpow_succ :
            α * (((m + 1 : ℕ) : ℝ) * α ^ m * δ) + δ ≤ ((m + 2 : ℕ) : ℝ) * α ^ (m + 1) * δ := by
          have hid : ((m + 2 : ℕ) : ℝ) * α ^ (m + 1) * δ -
              (α * (((m + 1 : ℕ) : ℝ) * α ^ m * δ) + δ) = (α ^ (m + 1) - 1) * δ := by
            push_cast
            rw [pow_succ']
            ring
          linarith [mul_nonneg (sub_nonneg.mpr hpow_ge1) hδ]
        have hγ_term : α * (((m + 1 : ℕ) : ℝ) * (α + β) ^ m * γ) ≤
            ((m + 2 : ℕ) : ℝ) * (α + β) ^ (m + 1) * γ := by
          have h1 : α ≤ α + β := by linarith
          have h2 : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (m + 1)
          calc α * (((m + 1 : ℕ) : ℝ) * (α + β) ^ m * γ)
              ≤ (α + β) * (((m + 2 : ℕ) : ℝ) * (α + β) ^ m * γ) := by
                refine mul_le_mul h1 ?_ (by positivity) hαβ0
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right h2 (pow_nonneg hαβ0 m)) hγ
            _ = ((m + 2 : ℕ) : ℝ) * (α + β) ^ (m + 1) * γ := by rw [pow_succ']; ring
        have hgoal : e 0 (m + 2) ≤
            ((m + 2 : ℕ) : ℝ) * α ^ (m + 1) * δ + ((m + 2 : ℕ) : ℝ) * (α + β) ^ (m + 1) * γ :=
          calc e 0 (m + 2)
              ≤ α * e 0 (m + 1) + δ := hm_step
            _ ≤ α * (((m + 1 : ℕ) : ℝ) * α ^ m * δ + ((m + 1 : ℕ) : ℝ) * (α + β) ^ m * γ) + δ := by
                gcongr
            _ = (α * (((m + 1 : ℕ) : ℝ) * α ^ m * δ) + δ) +
                  α * (((m + 1 : ℕ) : ℝ) * (α + β) ^ m * γ) := by ring
            _ ≤ ((m + 2 : ℕ) : ℝ) * α ^ (m + 1) * δ +
                  ((m + 2 : ℕ) : ℝ) * (α + β) ^ (m + 1) * γ := add_le_add hpow_succ hγ_term
        simpa only [Nat.zero_add, hch2, show m + 2 - 1 = m + 1 from rfl, Nat.sub_zero, pow_zero,
          mul_one] using hgoal
  | succ k ihk =>
    induction n with
    | zero =>
      rw [he0 (k + 1)]
      simp
    | succ m ihm =>
      rcases m with _ | m
      · have h0 : e (k + 1) 1 ≤ γ := by simpa [he0 (k + 1), he0 k] using hstep k 0
        have hch : Nat.choose 1 (k + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have hrhs :
            (Nat.choose (0 + 1) (k + 1 + 1) : ℝ) * α ^ (0 + 1 - 1 - (k + 1)) * β ^ (k + 1) * δ +
              ((0 + 1 : ℕ) : ℝ) * (α + β) ^ (0 + 1 - 1) * γ = γ := by
          simp [hch]
        rwa [hrhs]
      · simp only [Nat.add_sub_cancel] at ihm ⊢
        have ih_prev := ihk (m + 1)
        simp only [Nat.add_sub_cancel] at ih_prev
        have hrec := hstep k (m + 1)
        have hδ_part :
            α * ((Nat.choose (m + 1) (k + 2) : ℝ) * α ^ (m - (k + 1)) * β ^ (k + 1) * δ) +
              β * ((Nat.choose (m + 1) (k + 1) : ℝ) * α ^ (m - k) * β ^ k * δ) ≤
            (Nat.choose (m + 2) (k + 2) : ℝ) * α ^ (m + 1 - (k + 1)) * β ^ (k + 1) * δ := by
          rcases lt_or_ge m k with hmk | hkm
          · have hc1 : Nat.choose (m + 1) (k + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
            have hc2 : Nat.choose (m + 1) (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
            rw [hc1, hc2]
            simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
            positivity
          · rcases eq_or_lt_of_le hkm with rfl | hkm_lt
            · have hc1 : Nat.choose (k + 1) (k + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
              rw [hc1, Nat.choose_self, Nat.choose_self, Nat.sub_self,
                show k + 1 - (k + 1) = 0 from Nat.sub_self (k + 1)]
              simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.cast_one, pow_zero,
                one_mul]
              apply le_of_eq
              rw [pow_succ']
              ring
            · have hsub1 : m + 1 - (k + 1) = m - k := by omega
              have hpow_α : α * α ^ (m - (k + 1)) = α ^ (m - k) := by
                rw [← pow_succ', show m - (k + 1) + 1 = m - k by omega]
              have hpascal : (Nat.choose (m + 2) (k + 2) : ℝ) =
                  (Nat.choose (m + 1) (k + 1) : ℝ) + (Nat.choose (m + 1) (k + 2) : ℝ) := by
                exact_mod_cast Nat.choose_succ_succ (m + 1) (k + 1)
              apply le_of_eq
              rw [hsub1, hpascal,
                show α * ((Nat.choose (m + 1) (k + 2) : ℝ) * α ^ (m - (k + 1)) * β ^ (k + 1) * δ) =
                    (Nat.choose (m + 1) (k + 2) : ℝ) * (α * α ^ (m - (k + 1))) * β ^ (k + 1) * δ by
                  ring,
                hpow_α,
                show β * ((Nat.choose (m + 1) (k + 1) : ℝ) * α ^ (m - k) * β ^ k * δ) =
                    (Nat.choose (m + 1) (k + 1) : ℝ) * α ^ (m - k) * (β * β ^ k) * δ by ring,
                ← pow_succ']
              ring
        have hγ_part :
            α * (((m + 1 : ℕ) : ℝ) * (α + β) ^ m * γ) +
              β * (((m + 1 : ℕ) : ℝ) * (α + β) ^ m * γ) + γ ≤
            ((m + 2 : ℕ) : ℝ) * (α + β) ^ (m + 1) * γ := by
          have hpow_ge1 : 1 ≤ (α + β) ^ (m + 1) := one_le_pow₀ hαβ1
          have hid : ((m + 2 : ℕ) : ℝ) * (α + β) ^ (m + 1) * γ -
              (α * (((m + 1 : ℕ) : ℝ) * (α + β) ^ m * γ) +
                β * (((m + 1 : ℕ) : ℝ) * (α + β) ^ m * γ) + γ) =
              ((α + β) ^ (m + 1) - 1) * γ := by
            push_cast
            rw [pow_succ']
            ring
          linarith [mul_nonneg (sub_nonneg.mpr hpow_ge1) hγ]
        calc e (k + 1) (m + 2)
            ≤ α * e (k + 1) (m + 1) + β * e k (m + 1) + γ := hrec
          _ ≤ α * ((Nat.choose (m + 1) (k + 2) : ℝ) * α ^ (m - (k + 1)) * β ^ (k + 1) * δ +
                  ((m + 1 : ℕ) : ℝ) * (α + β) ^ m * γ) +
              β * ((Nat.choose (m + 1) (k + 1) : ℝ) * α ^ (m - k) * β ^ k * δ +
                  ((m + 1 : ℕ) : ℝ) * (α + β) ^ m * γ) + γ := by
              gcongr
          _ = (α * ((Nat.choose (m + 1) (k + 2) : ℝ) * α ^ (m - (k + 1)) * β ^ (k + 1) * δ) +
                β * ((Nat.choose (m + 1) (k + 1) : ℝ) * α ^ (m - k) * β ^ k * δ)) +
              (α * (((m + 1 : ℕ) : ℝ) * (α + β) ^ m * γ) +
                β * (((m + 1 : ℕ) : ℝ) * (α + β) ^ m * γ) + γ) := by ring
          _ ≤ (Nat.choose (m + 2) (k + 2) : ℝ) * α ^ (m + 1 - (k + 1)) * β ^ (k + 1) * δ +
                ((m + 2 : ℕ) : ℝ) * (α + β) ^ (m + 1) * γ := add_le_add hδ_part hγ_part

/-- **Finite-Step Parareal Error Recursion Bound (`n ≤ k`)**: for any bivariate sequence
`e : ℕ → ℕ → ℝ` vanishing at `n = 0` and satisfying the predictor-corrector step inequality
`∀ k n, e (k + 1) (n + 1) ≤ α * e (k + 1) n + β * e k n + γ` with `0 ≤ α`, `0 ≤ β`, `0 ≤ γ`, and
`1 ≤ α + β`, every step `n ≤ k` satisfies `e k n ≤ (n : ℝ) * (α + β) ^ (n - 1) * γ`
(independent of any `k = 0` coarse initialization inequality `e 0 (n + 1) ≤ α * e 0 n + δ`). -/
public theorem parareal_error_recursion_le {e : ℕ → ℕ → ℝ} {α β γ : ℝ}
    (he0 : ∀ k, e k 0 = 0)
    (hstep : ∀ k n, e (k + 1) (n + 1) ≤ α * e (k + 1) n + β * e k n + γ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hαβ : 1 ≤ α + β)
    {k n : ℕ} (hnk : n ≤ k) :
    e k n ≤ (n : ℝ) * (α + β) ^ (n - 1) * γ := by
  induction n generalizing k with
  | zero =>
    rw [he0 k]
    simp
  | succ m ih =>
    cases k with
    | zero => omega
    | succ j =>
      have hmj : m ≤ j := Nat.le_of_succ_le_succ hnk
      have ih1 := ih (Nat.le_succ_of_le hmj)
      have ih2 := ih hmj
      have hrec := hstep j m
      rcases m with _ | m
      · have h0 : e (j + 1) 1 ≤ γ := by simpa [he0 (j + 1), he0 j] using hrec
        have hrhs : ((0 + 1 : ℕ) : ℝ) * (α + β) ^ (0 + 1 - 1) * γ = γ := by simp
        rwa [hrhs]
      · simp only [Nat.add_sub_cancel] at ih1 ih2 ⊢
        have hpow_ge1 : 1 ≤ (α + β) ^ (m + 1) := one_le_pow₀ hαβ
        have hid : ((m + 2 : ℕ) : ℝ) * (α + β) ^ (m + 1) * γ -
            (α * (((m + 1 : ℕ) : ℝ) * (α + β) ^ m * γ) +
              β * (((m + 1 : ℕ) : ℝ) * (α + β) ^ m * γ) + γ) =
            ((α + β) ^ (m + 1) - 1) * γ := by
          push_cast
          rw [pow_succ']
          ring
        calc e (j + 1) (m + 2)
            ≤ α * e (j + 1) (m + 1) + β * e j (m + 1) + γ := hrec
          _ ≤ α * (((m + 1 : ℕ) : ℝ) * (α + β) ^ m * γ) +
                β * (((m + 1 : ℕ) : ℝ) * (α + β) ^ m * γ) + γ := by gcongr
          _ ≤ ((m + 2 : ℕ) : ℝ) * (α + β) ^ (m + 1) * γ := by
              linarith [mul_nonneg (sub_nonneg.mpr hpow_ge1) hγ]

/-- **Exponential Horizon Parareal Error Recursion Bound**: when `α = 1 + C₁ * ΔT`,
`β = C₂ * ΔT ^ (p + 1)`, and `γ = C₃ * ΔT * η` with `0 ≤ C₁, C₂, C₃, η`, `0 < ΔT ≤ T`,
`(N : ℝ) * ΔT = T`, `n ≤ N`, and `n ≤ k`, the Parareal error recursion satisfies the
mesh-independent horizon bound `e k n ≤ T * Real.exp ((C₁ + C₂ * T ^ p) * T) * C₃ * η`. -/
public theorem parareal_error_recursion_exp_le {e : ℕ → ℕ → ℝ} {C₁ C₂ C₃ ΔT T η : ℝ} {p N k n : ℕ}
    (he0 : ∀ m, e m 0 = 0)
    (hstep : ∀ m j,
      e (m + 1) (j + 1) ≤
        (1 + C₁ * ΔT) * e (m + 1) j + C₂ * ΔT ^ (p + 1) * e m j + C₃ * ΔT * η)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hη : 0 ≤ η)
    (hΔT : 0 < ΔT) (hΔT_le : ΔT ≤ T) (hNT : (N : ℝ) * ΔT = T)
    (hnN : n ≤ N) (hnk : n ≤ k) :
    e k n ≤ T * Real.exp ((C₁ + C₂ * T ^ p) * T) * C₃ * η := by
  have hT_pos : 0 < T := lt_of_lt_of_le hΔT hΔT_le
  have hC₁ΔT : 0 ≤ C₁ * ΔT := mul_nonneg hC₁ hΔT.le
  have hα : 0 ≤ 1 + C₁ * ΔT := by linarith
  have hβ : 0 ≤ C₂ * ΔT ^ (p + 1) := by positivity
  have hγ : 0 ≤ C₃ * ΔT * η := by positivity
  have hαβ : 1 ≤ (1 + C₁ * ΔT) + C₂ * ΔT ^ (p + 1) := by linarith
  have hbase := parareal_error_recursion_le he0 hstep hα hβ hγ hαβ hnk
  have hn_ΔT : (n : ℝ) * ΔT ≤ T := by
    calc (n : ℝ) * ΔT ≤ (N : ℝ) * ΔT :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnN) hΔT.le
      _ = T := hNT
  have hpow_T : ΔT ^ p ≤ T ^ p := pow_le_pow_left₀ hΔT.le hΔT_le p
  have hrate_le : C₁ * ΔT + C₂ * ΔT ^ (p + 1) ≤ (C₁ + C₂ * T ^ p) * ΔT := by
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hpow_T hC₂]
  have hpow_exp : ((1 + C₁ * ΔT) + C₂ * ΔT ^ (p + 1)) ^ (n - 1) ≤
      Real.exp ((C₁ + C₂ * T ^ p) * T) := by
    have h1_exp : (1 + C₁ * ΔT) + C₂ * ΔT ^ (p + 1) ≤ Real.exp ((C₁ + C₂ * T ^ p) * ΔT) := by
      have hexp := Real.add_one_le_exp ((C₁ + C₂ * T ^ p) * ΔT)
      linarith
    calc ((1 + C₁ * ΔT) + C₂ * ΔT ^ (p + 1)) ^ (n - 1)
        ≤ Real.exp ((C₁ + C₂ * T ^ p) * ΔT) ^ (n - 1) :=
          pow_le_pow_left₀ (by positivity) h1_exp (n - 1)
      _ = Real.exp (((n - 1 : ℕ) : ℝ) * ((C₁ + C₂ * T ^ p) * ΔT)) := by
          rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((C₁ + C₂ * T ^ p) * T) := by
          apply Real.exp_le_exp.mpr
          have hn1_le : ((n - 1 : ℕ) : ℝ) * ΔT ≤ T := by
            have hle_n : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
            exact (mul_le_mul_of_nonneg_right hle_n hΔT.le).trans hn_ΔT
          have hC_nn : 0 ≤ C₁ + C₂ * T ^ p := by positivity
          calc ((n - 1 : ℕ) : ℝ) * ((C₁ + C₂ * T ^ p) * ΔT)
              = (C₁ + C₂ * T ^ p) * (((n - 1 : ℕ) : ℝ) * ΔT) := by ring
            _ ≤ (C₁ + C₂ * T ^ p) * T := mul_le_mul_of_nonneg_left hn1_le hC_nn
  calc e k n
      ≤ (n : ℝ) * ((1 + C₁ * ΔT) + C₂ * ΔT ^ (p + 1)) ^ (n - 1) * (C₃ * ΔT * η) := hbase
    _ = ((n : ℝ) * ΔT) * ((1 + C₁ * ΔT) + C₂ * ΔT ^ (p + 1)) ^ (n - 1) * C₃ * η := by ring
    _ ≤ T * Real.exp ((C₁ + C₂ * T ^ p) * T) * C₃ * η := by
        have hprod : ((n : ℝ) * ΔT) * ((1 + C₁ * ΔT) + C₂ * ΔT ^ (p + 1)) ^ (n - 1) ≤
            T * Real.exp ((C₁ + C₂ * T ^ p) * T) :=
          mul_le_mul hn_ΔT hpow_exp (by positivity) hT_pos.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod hC₃) hη

end ErrorRecursion

/-! ### 4. Normed-Group Parareal Contraction and Finite-Horizon Global Convergence Bounds -/

section ConvergenceBounds

variable {E : Type*} [NormedAddCommGroup E]

/-- **Pre-Asymptotic Parareal Contraction Toward the Fine Rollout**: if on `n < N` the coarse
propagator has Lipschitz constant `L_G ≥ 1`, the coarse-fine defect `G n - F n` is bounded by `δ`
along `fineIterate F u₀` and has Lipschitz constant `L_D ≥ 0`, then for every iteration `k` and
coarse step `n ≤ N`,
`‖pararealIterate G F u₀ k n - fineIterate F u₀ n‖ ≤`
`(n.choose (k + 1) : ℝ) * L_G ^ (n - 1 - k) * L_D ^ k * δ`
(recovering exact vanishing `‖pararealIterate G F u₀ k n - fineIterate F u₀ n‖ = 0` for `n ≤ k`). -/
public theorem norm_pararealIterate_sub_fineIterate_le_pow {G F : ℕ → E → E} {u₀ : E}
    {L_G L_D δ : ℝ} {N : ℕ}
    (hLG : 1 ≤ L_G) (hLD : 0 ≤ L_D) (hδ : 0 ≤ δ)
    (hlip_G : ∀ n < N, ∀ v w, ‖G n v - G n w‖ ≤ L_G * ‖v - w‖)
    (hlip_diff : ∀ n < N, ∀ v w, ‖(G n v - F n v) - (G n w - F n w)‖ ≤ L_D * ‖v - w‖)
    (hloc : ∀ n < N, ‖G n (fineIterate F u₀ n) - F n (fineIterate F u₀ n)‖ ≤ δ)
    (k : ℕ) {n : ℕ} (hnN : n ≤ N) :
    ‖pararealIterate G F u₀ k n - fineIterate F u₀ n‖ ≤
      (Nat.choose n (k + 1) : ℝ) * L_G ^ (n - 1 - k) * L_D ^ k * δ := by
  let e : ℕ → ℕ → ℝ := fun m j ↦
    if j ≤ N then ‖pararealIterate G F u₀ m j - fineIterate F u₀ j‖ else 0
  have he0 : ∀ m, e m 0 = 0 := fun m ↦ by simp [e]
  have hinit : ∀ j, e 0 (j + 1) ≤ L_G * e 0 j + δ := fun j ↦ by
    by_cases hjN : j + 1 ≤ N
    · have hj_lt : j < N := Nat.lt_of_succ_le hjN
      have he_succ : e 0 (j + 1) =
          ‖G j (pararealIterate G F u₀ 0 j) - F j (fineIterate F u₀ j)‖ := by
        simp [e, hjN]
      have he_cur : e 0 j = ‖pararealIterate G F u₀ 0 j - fineIterate F u₀ j‖ := by
        simp [e, hj_lt.le]
      rw [he_succ, he_cur]
      have hdecomp : G j (pararealIterate G F u₀ 0 j) - F j (fineIterate F u₀ j) =
          (G j (pararealIterate G F u₀ 0 j) - G j (fineIterate F u₀ j)) +
            (G j (fineIterate F u₀ j) - F j (fineIterate F u₀ j)) := by abel
      rw [hdecomp]
      exact (norm_add_le _ _).trans (add_le_add (hlip_G j hj_lt _ _) (hloc j hj_lt))
    · have he_zero : e 0 (j + 1) = 0 := by simp [e, hjN]
      have he_nn : 0 ≤ e 0 j := by dsimp [e]; split_ifs <;> positivity
      rw [he_zero]
      positivity
  have hstep : ∀ m j, e (m + 1) (j + 1) ≤ L_G * e (m + 1) j + L_D * e m j + 0 := fun m j ↦ by
    rw [add_zero]
    by_cases hjN : j + 1 ≤ N
    · have hj_lt : j < N := Nat.lt_of_succ_le hjN
      have he_succ : e (m + 1) (j + 1) =
          ‖pararealIterate G F u₀ (m + 1) (j + 1) - fineIterate F u₀ (j + 1)‖ := by
        simp [e, hjN]
      have he_m1 : e (m + 1) j = ‖pararealIterate G F u₀ (m + 1) j - fineIterate F u₀ j‖ := by
        simp [e, hj_lt.le]
      have he_m : e m j = ‖pararealIterate G F u₀ m j - fineIterate F u₀ j‖ := by
        simp [e, hj_lt.le]
      rw [he_succ, he_m1, he_m]
      have hdecomp : pararealIterate G F u₀ (m + 1) (j + 1) - fineIterate F u₀ (j + 1) =
          (G j (pararealIterate G F u₀ (m + 1) j) - G j (fineIterate F u₀ j)) -
            ((G j (pararealIterate G F u₀ m j) - F j (pararealIterate G F u₀ m j)) -
              (G j (fineIterate F u₀ j) - F j (fineIterate F u₀ j))) := by
        rw [pararealIterate_succ_succ, fineIterate_succ]
        abel
      rw [hdecomp]
      exact (norm_sub_le _ _).trans
        (add_le_add (hlip_G j hj_lt _ _) (hlip_diff j hj_lt _ _))
    · have he_zero : e (m + 1) (j + 1) = 0 := by simp [e, hjN]
      have he1_nn : 0 ≤ e (m + 1) j := by dsimp [e]; split_ifs <;> positivity
      have he0_nn : 0 ≤ e m j := by dsimp [e]; split_ifs <;> positivity
      rw [he_zero]
      positivity
  have hfull := parareal_error_recursion_full_le he0 hinit hstep hLG hLD le_rfl hδ k n
  have hen : e k n = ‖pararealIterate G F u₀ k n - fineIterate F u₀ n‖ := by simp [e, hnN]
  simpa only [hen, mul_zero, add_zero] using hfull

/-- **Gander–Vandewalle / Bal Normed-Group Parareal Convergence Bound**: for propagators
`G F H : ℕ → E → E` and an exact reference trajectory `u : ℕ → E` with `u 0 = u₀` and
`∀ n < N, u (n + 1) = H n (u n)`, assuming fine local accuracy `‖F n v - H n v‖ ≤ C_F * ΔT * η`,
coarse local accuracy `‖G n v - H n v‖ ≤ C_G * ΔT ^ (p + 1)`, coarse stability
`‖G n v - G n w‖ - ‖v - w‖ ≤ C_L * ΔT * ‖v - w‖`, and coarse-exact defect Lipschitz stability
`‖G n v - G n w + H n w - H n ξ‖ - ‖v - ξ‖ ≤ C_L * ΔT * ‖v - ξ‖ + C_M * ΔT ^ (p + 1) * ‖w - ξ‖`
across `n < N`, every coarse step `n ≤ N` with `n ≤ k` satisfies
`‖pararealIterate G F u₀ k n - u n‖ ≤ T * Real.exp ((C_L + C_M * T ^ p) * T) * C_F * η`. -/
public theorem norm_pararealIterate_sub_le {G F H : ℕ → E → E} {u : ℕ → E} {u₀ : E}
    {C_F C_G C_L C_M ΔT T η : ℝ} {p N k n : ℕ}
    (hu0 : u 0 = u₀)
    (hu_step : ∀ m < N, u (m + 1) = H m (u m))
    (hF_loc : ∀ m < N, ∀ v, ‖F m v - H m v‖ ≤ C_F * ΔT * η)
    (hG_loc : ∀ m < N, ∀ v, ‖G m v - H m v‖ ≤ C_G * ΔT ^ (p + 1))
    (hG_lip : ∀ m < N, ∀ v w, ‖G m v - G m w‖ - ‖v - w‖ ≤ C_L * ΔT * ‖v - w‖)
    (hGH_lip : ∀ m < N, ∀ v w ξ,
      ‖G m v - G m w + H m w - H m ξ‖ - ‖v - ξ‖ ≤
        C_L * ΔT * ‖v - ξ‖ + C_M * ΔT ^ (p + 1) * ‖w - ξ‖)
    (hCF : 0 ≤ C_F) (hCG : 0 ≤ C_G) (hCL : 0 ≤ C_L) (hCM : 0 ≤ C_M) (hη : 0 ≤ η)
    (hΔT : 0 < ΔT) (hΔT_le : ΔT ≤ T) (hNT : (N : ℝ) * ΔT = T)
    (hnN : n ≤ N) (hnk : n ≤ k) :
    ‖pararealIterate G F u₀ k n - u n‖ ≤
      T * Real.exp ((C_L + C_M * T ^ p) * T) * C_F * η := by
  let e : ℕ → ℕ → ℝ := fun m j ↦
    if j ≤ N then ‖pararealIterate G F u₀ m j - u j‖ else 0
  have he0 : ∀ m, e m 0 = 0 := fun m ↦ by simp [e, hu0]
  have hinit : ∀ j, e 0 (j + 1) ≤ (1 + C_L * ΔT) * e 0 j + C_G * ΔT ^ (p + 1) := fun j ↦ by
    by_cases hjN : j + 1 ≤ N
    · have hj_lt : j < N := Nat.lt_of_succ_le hjN
      have he_succ : e 0 (j + 1) = ‖G j (pararealIterate G F u₀ 0 j) - H j (u j)‖ := by
        simp [e, hjN, hu_step j hj_lt]
      have he_cur : e 0 j = ‖pararealIterate G F u₀ 0 j - u j‖ := by simp [e, hj_lt.le]
      rw [he_succ, he_cur]
      have hdecomp : G j (pararealIterate G F u₀ 0 j) - H j (u j) =
          (G j (pararealIterate G F u₀ 0 j) - G j (u j)) + (G j (u j) - H j (u j)) := by abel
      rw [hdecomp]
      have h1 : ‖G j (pararealIterate G F u₀ 0 j) - G j (u j)‖ ≤
          (1 + C_L * ΔT) * ‖pararealIterate G F u₀ 0 j - u j‖ := by
        linarith [hG_lip j hj_lt (pararealIterate G F u₀ 0 j) (u j)]
      exact (norm_add_le _ _).trans (add_le_add h1 (hG_loc j hj_lt (u j)))
    · have he_zero : e 0 (j + 1) = 0 := by simp [e, hjN]
      have he_nn : 0 ≤ e 0 j := by dsimp [e]; split_ifs <;> positivity
      rw [he_zero]
      positivity
  have hstep : ∀ m j,
      e (m + 1) (j + 1) ≤
        (1 + C_L * ΔT) * e (m + 1) j + C_M * ΔT ^ (p + 1) * e m j + C_F * ΔT * η := fun m j ↦ by
    by_cases hjN : j + 1 ≤ N
    · have hj_lt : j < N := Nat.lt_of_succ_le hjN
      have he_succ : e (m + 1) (j + 1) =
          ‖pararealIterate G F u₀ (m + 1) (j + 1) - H j (u j)‖ := by
        simp [e, hjN, hu_step j hj_lt]
      have he_m1 : e (m + 1) j = ‖pararealIterate G F u₀ (m + 1) j - u j‖ := by
        simp [e, hj_lt.le]
      have he_m : e m j = ‖pararealIterate G F u₀ m j - u j‖ := by
        simp [e, hj_lt.le]
      rw [he_succ, he_m1, he_m]
      have hdecomp : pararealIterate G F u₀ (m + 1) (j + 1) - H j (u j) =
          (F j (pararealIterate G F u₀ m j) - H j (pararealIterate G F u₀ m j)) +
            (G j (pararealIterate G F u₀ (m + 1) j) - G j (pararealIterate G F u₀ m j) +
              H j (pararealIterate G F u₀ m j) - H j (u j)) := by
        rw [pararealIterate_succ_succ]
        abel
      rw [hdecomp]
      have h1 := hF_loc j hj_lt (pararealIterate G F u₀ m j)
      have h2 : ‖G j (pararealIterate G F u₀ (m + 1) j) - G j (pararealIterate G F u₀ m j) +
            H j (pararealIterate G F u₀ m j) - H j (u j)‖ ≤
          (1 + C_L * ΔT) * ‖pararealIterate G F u₀ (m + 1) j - u j‖ +
            C_M * ΔT ^ (p + 1) * ‖pararealIterate G F u₀ m j - u j‖ := by
        linarith [hGH_lip j hj_lt (pararealIterate G F u₀ (m + 1) j)
          (pararealIterate G F u₀ m j) (u j)]
      linarith [norm_add_le (F j (pararealIterate G F u₀ m j) - H j (pararealIterate G F u₀ m j))
        (G j (pararealIterate G F u₀ (m + 1) j) - G j (pararealIterate G F u₀ m j) +
          H j (pararealIterate G F u₀ m j) - H j (u j))]
    · have he_zero : e (m + 1) (j + 1) = 0 := by simp [e, hjN]
      have he1_nn : 0 ≤ e (m + 1) j := by dsimp [e]; split_ifs <;> positivity
      have he0_nn : 0 ≤ e m j := by dsimp [e]; split_ifs <;> positivity
      rw [he_zero]
      positivity
  -- Evaluate `parareal_error_recursion_full_le` at `(k, n)` where `n ≤ k` so `n.choose (k + 1) = 0`
  have hα1 : 1 ≤ 1 + C_L * ΔT := le_add_of_nonneg_right (mul_nonneg hCL hΔT.le)
  have hfull := parareal_error_recursion_full_le he0 hinit hstep hα1
    (by positivity) (by positivity) (by positivity) k n
  have hch_zero : Nat.choose n (k + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le hnk)
  rw [hch_zero] at hfull
  simp only [Nat.cast_zero, zero_mul, zero_add] at hfull
  have hT_pos : 0 < T := lt_of_lt_of_le hΔT hΔT_le
  have hn_ΔT : (n : ℝ) * ΔT ≤ T := by
    calc (n : ℝ) * ΔT ≤ (N : ℝ) * ΔT :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnN) hΔT.le
      _ = T := hNT
  have hpow_T : ΔT ^ p ≤ T ^ p := pow_le_pow_left₀ hΔT.le hΔT_le p
  have hrate_le : C_L * ΔT + C_M * ΔT ^ (p + 1) ≤ (C_L + C_M * T ^ p) * ΔT := by
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hpow_T hCM]
  have hpow_exp : ((1 + C_L * ΔT) + C_M * ΔT ^ (p + 1)) ^ (n - 1) ≤
      Real.exp ((C_L + C_M * T ^ p) * T) := by
    have h1_exp : (1 + C_L * ΔT) + C_M * ΔT ^ (p + 1) ≤ Real.exp ((C_L + C_M * T ^ p) * ΔT) := by
      linarith [Real.add_one_le_exp ((C_L + C_M * T ^ p) * ΔT)]
    calc ((1 + C_L * ΔT) + C_M * ΔT ^ (p + 1)) ^ (n - 1)
        ≤ Real.exp ((C_L + C_M * T ^ p) * ΔT) ^ (n - 1) :=
          pow_le_pow_left₀ (by positivity) h1_exp (n - 1)
      _ = Real.exp (((n - 1 : ℕ) : ℝ) * ((C_L + C_M * T ^ p) * ΔT)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((C_L + C_M * T ^ p) * T) := by
          apply Real.exp_le_exp.mpr
          have hn1_le : ((n - 1 : ℕ) : ℝ) * ΔT ≤ T := by
            have hle_n : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
            exact (mul_le_mul_of_nonneg_right hle_n hΔT.le).trans hn_ΔT
          have hC_nn : 0 ≤ C_L + C_M * T ^ p := by positivity
          calc ((n - 1 : ℕ) : ℝ) * ((C_L + C_M * T ^ p) * ΔT)
              = (C_L + C_M * T ^ p) * (((n - 1 : ℕ) : ℝ) * ΔT) := by ring
            _ ≤ (C_L + C_M * T ^ p) * T := mul_le_mul_of_nonneg_left hn1_le hC_nn
  have hen : e k n = ‖pararealIterate G F u₀ k n - u n‖ := by simp [e, hnN]
  rw [← hen]
  calc e k n
      ≤ (n : ℝ) * ((1 + C_L * ΔT) + C_M * ΔT ^ (p + 1)) ^ (n - 1) * (C_F * ΔT * η) := hfull
    _ = ((n : ℝ) * ΔT) * ((1 + C_L * ΔT) + C_M * ΔT ^ (p + 1)) ^ (n - 1) * C_F * η := by ring
    _ ≤ T * Real.exp ((C_L + C_M * T ^ p) * T) * C_F * η := by
        have hprod : ((n : ℝ) * ΔT) * ((1 + C_L * ΔT) + C_M * ΔT ^ (p + 1)) ^ (n - 1) ≤
            T * Real.exp ((C_L + C_M * T ^ p) * T) :=
          mul_le_mul hn_ΔT hpow_exp (by positivity) hT_pos.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod hCF) hη

/-- **Single-Step Power Specialization (`‖F n v - H n v‖ ≤ C_F * Δt ^ (q + 1)`)**: when the
coarse-interval fine propagator satisfies `‖F n v - H n v‖ ≤ C_F * Δt ^ (q + 1)` with
`0 ≤ Δt ≤ ΔT`, bounding `Δt ^ (q + 1) ≤ ΔT * Δt ^ q` yields the `O(Δt ^ q)` global convergence
bound `‖pararealIterate G F u₀ k n - u n‖ ≤ T * Real.exp ((C_L + C_M * T ^ p) * T) * C_F * Δt ^ q`
for all `n ≤ N` and `n ≤ k`. -/
public theorem norm_pararealIterate_sub_le_of_step_pow {G F H : ℕ → E → E} {u : ℕ → E} {u₀ : E}
    {C_F C_G C_L C_M Δt ΔT T : ℝ} {p q N k n : ℕ}
    (hu0 : u 0 = u₀)
    (hu_step : ∀ m < N, u (m + 1) = H m (u m))
    (hF_loc : ∀ m < N, ∀ v, ‖F m v - H m v‖ ≤ C_F * Δt ^ (q + 1))
    (hG_loc : ∀ m < N, ∀ v, ‖G m v - H m v‖ ≤ C_G * ΔT ^ (p + 1))
    (hG_lip : ∀ m < N, ∀ v w, ‖G m v - G m w‖ - ‖v - w‖ ≤ C_L * ΔT * ‖v - w‖)
    (hGH_lip : ∀ m < N, ∀ v w ξ,
      ‖G m v - G m w + H m w - H m ξ‖ - ‖v - ξ‖ ≤
        C_L * ΔT * ‖v - ξ‖ + C_M * ΔT ^ (p + 1) * ‖w - ξ‖)
    (hCF : 0 ≤ C_F) (hCG : 0 ≤ C_G) (hCL : 0 ≤ C_L) (hCM : 0 ≤ C_M)
    (hΔt0 : 0 ≤ Δt) (hΔt_le : Δt ≤ ΔT) (hΔT : 0 < ΔT) (hΔT_le : ΔT ≤ T)
    (hNT : (N : ℝ) * ΔT = T) (hnN : n ≤ N) (hnk : n ≤ k) :
    ‖pararealIterate G F u₀ k n - u n‖ ≤
      T * Real.exp ((C_L + C_M * T ^ p) * T) * C_F * Δt ^ q := by
  refine norm_pararealIterate_sub_le hu0 hu_step ?_ hG_loc hG_lip hGH_lip
    hCF hCG hCL hCM (pow_nonneg hΔt0 q) hΔT hΔT_le hNT hnN hnk
  intro m hm v
  calc ‖F m v - H m v‖
      ≤ C_F * Δt ^ (q + 1) := hF_loc m hm v
    _ = C_F * Δt * Δt ^ q := by rw [pow_succ']; ring
    _ ≤ C_F * ΔT * Δt ^ q := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔt_le hCF) (pow_nonneg hΔt0 q)

/-- **Substepped Fine-Propagator Local Accumulation Lemma**: if `M` fine substeps `F_sub` of step
size `Δt` (`(M : ℝ) * Δt = ΔT`, `0 ≤ Δt`, `0 ≤ L_H`) approximate exact substeps `H_sub` with
`‖F_sub l v - H_sub l v‖ ≤ C_F * Δt ^ (q + 1)` and
`‖H_sub l v - H_sub l w‖ ≤ (1 + L_H * Δt) * ‖v - w‖`, then the `M`-substep propagators satisfy
`‖substepPropagator F_sub M n v - substepPropagator H_sub M n v‖ ≤`
`C_F * exp (L_H * ΔT) * ΔT * Δt ^ q`. -/
public theorem norm_substepPropagator_sub_le {F_sub H_sub : ℕ → E → E}
    {C_F L_H Δt ΔT : ℝ} {M q n : ℕ}
    (hCF : 0 ≤ C_F) (hLH : 0 ≤ L_H) (hΔt : 0 ≤ Δt) (hMΔt : (M : ℝ) * Δt = ΔT)
    (hloc : ∀ j < M, ∀ v, ‖F_sub (n * M + j) v - H_sub (n * M + j) v‖ ≤ C_F * Δt ^ (q + 1))
    (hlip : ∀ j < M, ∀ v w,
      ‖H_sub (n * M + j) v - H_sub (n * M + j) w‖ ≤ (1 + L_H * Δt) * ‖v - w‖)
    (v : E) :
    ‖substepPropagator F_sub M n v - substepPropagator H_sub M n v‖ ≤
      C_F * Real.exp (L_H * ΔT) * ΔT * Δt ^ q := by
  have hrec : ∀ m ≤ M,
      ‖fineIterate (fun j ↦ F_sub (n * M + j)) v m -
          fineIterate (fun j ↦ H_sub (n * M + j)) v m‖ ≤
        (m : ℝ) * (1 + L_H * Δt) ^ (m - 1) * (C_F * Δt ^ (q + 1)) := by
    intro m hmM
    induction m with
    | zero => simp
    | succ r ih =>
      have hr_lt : r < M := Nat.lt_of_succ_le hmM
      have ihr := ih hr_lt.le
      rw [fineIterate_succ, fineIterate_succ]
      set vf := fineIterate (fun j ↦ F_sub (n * M + j)) v r
      set vh := fineIterate (fun j ↦ H_sub (n * M + j)) v r
      have hdecomp : F_sub (n * M + r) vf - H_sub (n * M + r) vh =
          (F_sub (n * M + r) vf - H_sub (n * M + r) vf) +
            (H_sub (n * M + r) vf - H_sub (n * M + r) vh) := by abel
      rw [hdecomp]
      have hstep_r : ‖(F_sub (n * M + r) vf - H_sub (n * M + r) vf) +
            (H_sub (n * M + r) vf - H_sub (n * M + r) vh)‖ ≤
          C_F * Δt ^ (q + 1) + (1 + L_H * Δt) * ‖vf - vh‖ :=
        (norm_add_le _ _).trans (add_le_add (hloc r hr_lt vf) (hlip r hr_lt vf vh))
      rcases r with _ | r
      · have hv_eq : vf - vh = 0 := sub_self v
        rw [hv_eq, norm_zero, mul_zero, add_zero] at hstep_r
        simpa using hstep_r
      · simp only [Nat.add_sub_cancel] at ihr ⊢
        have hpow_ge1 : 1 ≤ (1 + L_H * Δt) ^ (r + 1) := one_le_pow₀ (by nlinarith)
        have hid : ((r + 2 : ℕ) : ℝ) * (1 + L_H * Δt) ^ (r + 1) * (C_F * Δt ^ (q + 1)) -
            (C_F * Δt ^ (q + 1) +
              (1 + L_H * Δt) * (((r + 1 : ℕ) : ℝ) * (1 + L_H * Δt) ^ r * (C_F * Δt ^ (q + 1)))) =
            ((1 + L_H * Δt) ^ (r + 1) - 1) * (C_F * Δt ^ (q + 1)) := by
          push_cast
          rw [pow_succ']
          ring
        calc ‖(F_sub (n * M + (r + 1)) vf - H_sub (n * M + (r + 1)) vf) +
                (H_sub (n * M + (r + 1)) vf - H_sub (n * M + (r + 1)) vh)‖
            ≤ C_F * Δt ^ (q + 1) + (1 + L_H * Δt) * ‖vf - vh‖ := hstep_r
          _ ≤ C_F * Δt ^ (q + 1) +
                (1 + L_H * Δt) *
                  (((r + 1 : ℕ) : ℝ) * (1 + L_H * Δt) ^ r * (C_F * Δt ^ (q + 1))) := by
              gcongr
          _ ≤ ((r + 2 : ℕ) : ℝ) * (1 + L_H * Δt) ^ (r + 1) * (C_F * Δt ^ (q + 1)) := by
              linarith [mul_nonneg (sub_nonneg.mpr hpow_ge1)
                (show 0 ≤ C_F * Δt ^ (q + 1) by positivity)]
  have hM := hrec M le_rfl
  rw [← substepPropagator_def, ← substepPropagator_def] at hM
  have hΔT_nn : 0 ≤ ΔT := by rw [← hMΔt]; positivity
  have hpow_exp : (1 + L_H * Δt) ^ (M - 1) ≤ Real.exp (L_H * ΔT) := by
    calc (1 + L_H * Δt) ^ (M - 1)
        ≤ Real.exp (L_H * Δt) ^ (M - 1) :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (L_H * Δt)]) (M - 1)
      _ = Real.exp (((M - 1 : ℕ) : ℝ) * (L_H * Δt)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (L_H * ΔT) := by
          apply Real.exp_le_exp.mpr
          have hM1 : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
          calc ((M - 1 : ℕ) : ℝ) * (L_H * Δt)
              = L_H * (((M - 1 : ℕ) : ℝ) * Δt) := by ring
            _ ≤ L_H * ((M : ℝ) * Δt) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM1 hΔt) hLH
            _ = L_H * ΔT := by rw [hMΔt]
  calc ‖substepPropagator F_sub M n v - substepPropagator H_sub M n v‖
      ≤ (M : ℝ) * (1 + L_H * Δt) ^ (M - 1) * (C_F * Δt ^ (q + 1)) := hM
    _ = C_F * (1 + L_H * Δt) ^ (M - 1) * ((M : ℝ) * Δt) * Δt ^ q := by rw [pow_succ']; ring
    _ = C_F * (1 + L_H * Δt) ^ (M - 1) * ΔT * Δt ^ q := by rw [hMΔt]
    _ ≤ C_F * Real.exp (L_H * ΔT) * ΔT * Δt ^ q := by gcongr

/-- **Substepped Parareal Global Convergence Bound**: combining `norm_substepPropagator_sub_le`
with `norm_pararealIterate_sub_le` for an `M`-substepped fine propagator `substepPropagator F_sub M`
yields the global `O(Δt ^ q)` Parareal error bound at `k ≥ n`. -/
public theorem norm_pararealIterate_sub_le_of_substep_pow {G F_sub H_sub : ℕ → E → E} {u : ℕ → E}
    {u₀ : E} {C_F C_G C_L C_M L_H Δt ΔT T : ℝ} {p q M N k n : ℕ}
    (hu0 : u 0 = u₀)
    (hu_step : ∀ m < N, u (m + 1) = substepPropagator H_sub M m (u m))
    (hF_sub_loc : ∀ m < N, ∀ j < M, ∀ v,
      ‖F_sub (m * M + j) v - H_sub (m * M + j) v‖ ≤ C_F * Δt ^ (q + 1))
    (hH_sub_lip : ∀ m < N, ∀ j < M, ∀ v w,
      ‖H_sub (m * M + j) v - H_sub (m * M + j) w‖ ≤ (1 + L_H * Δt) * ‖v - w‖)
    (hG_loc : ∀ m < N, ∀ v, ‖G m v - substepPropagator H_sub M m v‖ ≤ C_G * ΔT ^ (p + 1))
    (hG_lip : ∀ m < N, ∀ v w, ‖G m v - G m w‖ - ‖v - w‖ ≤ C_L * ΔT * ‖v - w‖)
    (hGH_lip : ∀ m < N, ∀ v w ξ,
      ‖G m v - G m w + substepPropagator H_sub M m w - substepPropagator H_sub M m ξ‖ -
        ‖v - ξ‖ ≤ C_L * ΔT * ‖v - ξ‖ + C_M * ΔT ^ (p + 1) * ‖w - ξ‖)
    (hCF : 0 ≤ C_F) (hCG : 0 ≤ C_G) (hCL : 0 ≤ C_L) (hCM : 0 ≤ C_M) (hLH : 0 ≤ L_H)
    (hΔt : 0 ≤ Δt) (hMΔt : (M : ℝ) * Δt = ΔT) (hΔT : 0 < ΔT) (hΔT_le : ΔT ≤ T)
    (hNT : (N : ℝ) * ΔT = T) (hnN : n ≤ N) (hnk : n ≤ k) :
    ‖pararealIterate G (substepPropagator F_sub M) u₀ k n - u n‖ ≤
      T * Real.exp ((C_L + C_M * T ^ p) * T) * (C_F * Real.exp (L_H * ΔT)) * Δt ^ q := by
  refine norm_pararealIterate_sub_le hu0 hu_step ?_ hG_loc hG_lip hGH_lip
    (by positivity) hCG hCL hCM (pow_nonneg hΔt q) hΔT hΔT_le hNT hnN hnk
  intro m hm v
  exact (norm_substepPropagator_sub_le hCF hLH hΔt hMΔt (hF_sub_loc m hm) (hH_sub_lip m hm)
    v).trans_eq (by ring)

end ConvergenceBounds

/-! ### 5. Concrete Scalar Witnesses and Sharpness of the Iteration Count `n ≤ k` -/

section ScalarWitnesses

/-- **Concrete Exponential-Decay Witness (`k = 0` Strict Error)**: for the scalar implicit-Euler
coarse propagator `G(x) = (1 + ΔT)⁻¹ x` and exact exponential-decay propagator
`H(x) = F(x) = exp(-ΔT) x` (`ΔT > 0`, initial value `u₀ = 1`), the `k = 0` Parareal prediction at
`N = 2` incurs strictly positive error `|(1 + ΔT)⁻² - exp(-2 ΔT)| > 0`. -/
public theorem pararealIterate_expDecay_zero_error_pos {ΔT : ℝ} (hΔT : 0 < ΔT) :
    0 < ‖pararealIterate (fun _ x ↦ (1 + ΔT)⁻¹ * x) (fun _ x ↦ Real.exp (-ΔT) * x) 1 0 2 -
          fineIterate (fun _ x ↦ Real.exp (-ΔT) * x) 1 2‖ := by
  have hG2 : pararealIterate (fun _ x ↦ (1 + ΔT)⁻¹ * x) (fun _ x ↦ Real.exp (-ΔT) * x) 1 0 2 =
      ((1 + ΔT)⁻¹) ^ 2 := by
    rw [pararealIterate_zero_left]
    simp only [fineIterate_succ, fineIterate_zero]
    ring
  have hF2 : fineIterate (fun _ x ↦ Real.exp (-ΔT) * x) 1 2 = (Real.exp (-ΔT)) ^ 2 := by
    simp only [fineIterate_succ, fineIterate_zero]
    ring
  rw [hG2, hF2, Real.norm_eq_abs, abs_pos]
  have hexp_lt : Real.exp (-ΔT) < (1 + ΔT)⁻¹ := by
    rw [Real.exp_neg]
    have h1_lt : 1 + ΔT < Real.exp ΔT := by
      have hsq := Real.quadratic_le_exp_of_nonneg hΔT.le
      have hpos_sq : 0 < ΔT ^ 2 / 2 := by positivity
      linarith
    exact inv_strictAnti₀ (by linarith) h1_lt
  have hsq_lt : (Real.exp (-ΔT)) ^ 2 < ((1 + ΔT)⁻¹) ^ 2 :=
    pow_lt_pow_left₀ hexp_lt (Real.exp_pos (-ΔT)).le two_ne_zero
  linarith

/-- **Concrete Exponential-Decay Witness (`k = 2` Exact Termination)**: for the same implicit-Euler
coarse propagator `G(x) = (1 + ΔT)⁻¹ x` and exact fine propagator `F(x) = exp(-ΔT) x` on `ℝ`,
two Parareal iterations (`k = 2`) recover the exact solution `exp(-2 ΔT) * u₀` at `N = 2` with zero
error. -/
public theorem pararealIterate_expDecay_two_eq (ΔT u₀ : ℝ) :
    pararealIterate (fun _ x ↦ (1 + ΔT)⁻¹ * x) (fun _ x ↦ Real.exp (-ΔT) * x) u₀ 2 2 =
      Real.exp (-2 * ΔT) * u₀ := by
  rw [pararealIterate_eq_fineIterate_of_le _ _ u₀ (le_rfl : 2 ≤ 2)]
  simp only [fineIterate_succ, fineIterate_zero]
  rw [← mul_assoc, ← Real.exp_add]
  ring_nf

/-- **Sharpness Witness for `n ≤ k` in `norm_pararealIterate_sub_le`**: there exist concrete scalar
propagators `G, F, H : ℕ → ℝ → ℝ`, exact trajectory `u : ℕ → ℝ`, initial state `u₀ : ℝ`, and
constants `C_F, C_G, C_L, C_M, ΔT, T, η` (`η = 0`, `C_G > 0`, `N = 1`, `p = 1`) satisfying every
propagator, stability, and mesh hypothesis of `norm_pararealIterate_sub_le`, yet at `k = 0 < n = 1`
the Parareal iterate violates `‖pararealIterate G F u₀ k n - u n‖ ≤ C * η` for every `C : ℝ`
(in particular for `C = T * exp ((C_L + C_M * T ^ p) * T) * C_F`, where the right-hand side is `0`
while the actual error is `1 > 0`). -/
public theorem exists_pararealIterate_lt_iter_error_pos :
    ∃ (G F H : ℕ → ℝ → ℝ) (u : ℕ → ℝ) (u₀ C_F C_G C_L C_M ΔT T η : ℝ) (p N : ℕ),
      u 0 = u₀ ∧
      (∀ m < N, u (m + 1) = H m (u m)) ∧
      (∀ m < N, ∀ v, ‖F m v - H m v‖ ≤ C_F * ΔT * η) ∧
      (∀ m < N, ∀ v, ‖G m v - H m v‖ ≤ C_G * ΔT ^ (p + 1)) ∧
      (∀ m < N, ∀ v w, ‖G m v - G m w‖ - ‖v - w‖ ≤ C_L * ΔT * ‖v - w‖) ∧
      (∀ m < N, ∀ v w ξ,
        ‖G m v - G m w + H m w - H m ξ‖ - ‖v - ξ‖ ≤
          C_L * ΔT * ‖v - ξ‖ + C_M * ΔT ^ (p + 1) * ‖w - ξ‖) ∧
      0 ≤ C_F ∧ 0 < C_G ∧ 0 ≤ C_L ∧ 0 ≤ C_M ∧ η = 0 ∧
      0 < ΔT ∧ ΔT ≤ T ∧ (N : ℝ) * ΔT = T ∧
      ∀ C : ℝ, C * η < ‖pararealIterate G F u₀ 0 1 - u 1‖ := by
  refine ⟨fun _ x ↦ x + 1, fun _ x ↦ x, fun _ x ↦ x, fun _ ↦ 0,
    0, 1, 1, 0, 0, 1, 1, 0, 1, 1, rfl, ?_, ?_, ?_, ?_, ?_,
    zero_le_one, zero_lt_one, le_rfl, le_rfl, rfl, zero_lt_one, le_rfl, by norm_num, ?_⟩
  · intro m hm
    obtain rfl : m = 0 := by omega
    rfl
  · intro _ _ v
    simp
  · intro _ _ v
    simp
  · intro _ _ v w
    have hsub : (v + 1) - (w + 1) = v - w := by ring
    rw [hsub]
    simp
  · intro _ _ v w ξ
    have hcomb : (v + 1) - (w + 1) + w - ξ = v - ξ := by ring
    rw [hcomb]
    simp
  · intro C
    simp

end ScalarWitnesses

end NumericalAnalysis
