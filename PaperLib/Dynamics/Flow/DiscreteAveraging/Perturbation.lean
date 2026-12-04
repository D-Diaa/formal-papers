module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Module.Basic

import PaperLib.Dynamics.Flow.DiscreteAveraging.Basic

/-!
# Perturbation Error Bounds for Periodic Discrete-Time Averaging

This module develops explicit quantitative perturbation estimates comparing time-periodic
forward-Euler discrete-time trajectories against their period-averaged systems on a real normed
vector space $E$:

1. **Periodic and averaged Euler trajectories**:
   Recursive step maps `PaperLib.Dynamics.periodicStepEuler`, period-averaged vector field
   `PaperLib.Dynamics.averagedDrift`, averaged Euler trajectory
   `PaperLib.Dynamics.averagedStepEuler`, and uniform norm/Lipschitz bounds
   `PaperLib.Dynamics.norm_averagedDrift_le` and `PaperLib.Dynamics.norm_averagedDrift_sub_le`.
2. **Intra-block drift and single-block averaging bounds**:
   General recursive intra-block drift `PaperLib.Dynamics.norm_euler_rec_sub_block_start_le`,
   iterated step identity `PaperLib.Dynamics.averagedStepEuler_add_eq_iterate`, linear-in-$h$
   intra-block variation bounds `PaperLib.Dynamics.norm_periodicStepEuler_sub_block_start_le` and
   `PaperLib.Dynamics.norm_averagedStepEuler_sub_block_start_le`, the $O(h^2)$ single-block periodic
   averaging error estimate `PaperLib.Dynamics.norm_periodicStepEuler_block_sub_averaged_le`, the
   contractive single-block bound
   `PaperLib.Dynamics.norm_periodicStepEuler_block_sub_averaged_le_of_contractive`, and the
   block-to-all-steps extension `PaperLib.Dynamics.block_decay_to_all_steps`.
3. **Finite-horizon and contractive infinite-horizon $O(h)$ periodic averaging**:
   Uniform $O(h)$ tracking `PaperLib.Dynamics.norm_periodicStepEuler_sub_averaged_le_of_le` on
   $0 \le k \le \lfloor T / h \rfloor$, and uniform exponential-plus-$O(h)$ input-to-state
   tracking `PaperLib.Dynamics.norm_periodicStepEuler_sub_averaged_le_exp` for all $k \in
   \mathbb{N}$ when $\Phi_h(x) = x + h \bar{F}(x)$ is $(1 - \alpha h)$-contractive on
   $\mathrm{Metric.closedBall}\,x_c\,R$.

## Main declarations

- `PaperLib.Dynamics.periodicStepEuler`, `PaperLib.Dynamics.periodicStepEuler_def`,
  `PaperLib.Dynamics.periodicStepEuler_zero`, `PaperLib.Dynamics.periodicStepEuler_succ`,
  `PaperLib.Dynamics.averagedDrift`, `PaperLib.Dynamics.averagedDrift_def`,
  `PaperLib.Dynamics.averagedDrift_apply`, `PaperLib.Dynamics.averagedStepEuler`,
  `PaperLib.Dynamics.averagedStepEuler_def`, `PaperLib.Dynamics.averagedStepEuler_zero`,
  `PaperLib.Dynamics.averagedStepEuler_succ`, `PaperLib.Dynamics.norm_averagedDrift_le`,
  `PaperLib.Dynamics.norm_averagedDrift_sub_le`.
- `PaperLib.Dynamics.norm_euler_rec_sub_block_start_le`,
  `PaperLib.Dynamics.averagedStepEuler_add_eq_iterate`,
  `PaperLib.Dynamics.norm_periodicStepEuler_sub_block_start_le`,
  `PaperLib.Dynamics.norm_averagedStepEuler_sub_block_start_le`,
  `PaperLib.Dynamics.norm_periodicStepEuler_block_sub_averaged_le`,
  `PaperLib.Dynamics.norm_periodicStepEuler_block_sub_averaged_le_of_contractive`,
  `PaperLib.Dynamics.block_decay_to_all_steps`.
- `PaperLib.Dynamics.norm_periodicStepEuler_sub_averaged_le_of_le`,
  `PaperLib.Dynamics.norm_periodicStepEuler_sub_averaged_le_exp`.
-/

public section

namespace PaperLib.Dynamics

section ScalarHelpers

private lemma one_sub_pow_le_exp_neg_mul {α h : ℝ} (m : ℕ) (hαh : α * h ≤ 1) :
    (1 - α * h) ^ m ≤ Real.exp (-((m : ℝ) * α * h)) := by
  have h2 : 1 - α * h ≤ Real.exp (-(α * h)) := by linarith [Real.add_one_le_exp (-(α * h))]
  calc
    (1 - α * h) ^ m ≤ (Real.exp (-(α * h))) ^ m := pow_le_pow_left₀ (by linarith) h2 m
    _ = Real.exp (-((m : ℝ) * α * h)) := by rw [← Real.exp_nat_mul]; congr 1; ring

private lemma one_sub_one_sub_pow_ge {α h : ℝ} {m : ℕ} (hm : 1 ≤ m) (hα : 0 ≤ α) (hh : 0 ≤ h)
    (hmαh : (m : ℝ) * α * h ≤ 1) :
    (m : ℝ) * α * h / 2 ≤ 1 - (1 - α * h) ^ m := by
  set u := α * h
  have hu₀ : 0 ≤ u := mul_nonneg hα hh
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hu₁ : u ≤ 1 := by nlinarith
  have hprod : (1 - u) ^ m * (1 + u) ^ m ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have hbern : 1 + (m : ℝ) * u ≤ (1 + u) ^ m := by
    simpa [mul_comm] using one_add_mul_le_pow (by linarith : -2 ≤ u) m
  have hmu_pos : 0 < 1 + (m : ℝ) * u := by positivity
  have hpow_le : (1 - u) ^ m ≤ 1 / (1 + (m : ℝ) * u) :=
    (le_div_iff₀ hmu_pos).mpr
      ((mul_le_mul_of_nonneg_left hbern (pow_nonneg (by linarith) m)).trans hprod)
  have hsub_ge : (m : ℝ) * u / (1 + (m : ℝ) * u) ≤ 1 - (1 - u) ^ m := by
    have : 1 - 1 / (1 + (m : ℝ) * u) = (m : ℝ) * u / (1 + (m : ℝ) * u) := by
      field_simp [hmu_pos.ne']; ring
    linarith
  have hmu_nn : 0 ≤ (m : ℝ) * u := mul_nonneg (Nat.cast_nonneg m) hu₀
  have : (m : ℝ) * u ≤ 1 := by dsimp [u]; linarith
  simpa [u, mul_assoc] using
    (div_le_div_of_nonneg_left hmu_nn hmu_pos (by linarith : 1 + (m : ℝ) * u ≤ 2)).trans
      hsub_ge

private lemma one_sub_exp_neg_ge {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    z / 2 ≤ 1 - Real.exp (-z) := by
  have h1 : 1 ≤ (1 - z / 2) * Real.exp z :=
    (by nlinarith : 1 ≤ (1 - z / 2) * (z + 1)).trans
      (mul_le_mul_of_nonneg_left (Real.add_one_le_exp z) (by linarith))
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-z)).le
  rw [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h2
  linarith

private lemma geom_sum_le_inv_one_sub {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, a ^ i ≤ 1 / (1 - a) := by
  rw [geom_sum_eq ha₁.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg ha₀ n]) (sub_pos.mpr ha₁).le

private lemma le_of_discrete_gronwall_le {e c d : ℕ → ℝ} {n : ℕ}
    (he₀ : 0 ≤ e 0) (hc : ∀ k < n, 0 ≤ c k) (hd : ∀ k < n, 0 ≤ d k)
    (hstep : ∀ k < n, e (k + 1) ≤ (1 + c k) * e k + d k) :
    e n ≤ Real.exp (∑ k ∈ Finset.range n, c k) * (e 0 + ∑ k ∈ Finset.range n, d k) := by
  let e' : ℕ → ℝ := fun k ↦ if k ≤ n then max (e k) 0 else 0
  let c' : ℕ → ℝ := fun k ↦ if k < n then c k else 0
  let d' : ℕ → ℝ := fun k ↦ if k < n then d k else 0
  have he'0 : e' 0 = e 0 := by simp [e', max_eq_left he₀]
  have hstep' : ∀ k, e' (k + 1) ≤ (1 + c' k) * e' k + d' k := fun k ↦ by
    dsimp [e', c', d']
    by_cases hk : k < n
    · have hk1 : k + 1 ≤ n := hk
      simp only [hk, hk1, hk.le, ↓reduceIte]
      have hck : 0 ≤ 1 + c k := by linarith [hc k hk]
      have hdk : 0 ≤ d k := hd k hk
      refine max_le ?_ (by positivity)
      linarith [hstep k hk, mul_le_mul_of_nonneg_left (le_max_left (e k) 0) hck]
    · have hk1 : ¬ k + 1 ≤ n := by omega
      simp only [hk, hk1, ↓reduceIte, add_zero, one_mul]
      split_ifs <;> positivity
  have hgron := le_of_discrete_gronwall (by rw [he'0]; exact he₀)
    (fun k ↦ if hk : k < n then by simpa [c', hk] using hc k hk else by simp [c', hk])
    (fun k ↦ if hk : k < n then by simpa [d', hk] using hd k hk else by simp [d', hk]) hstep' n
  have hsc : ∑ k ∈ Finset.range n, c' k = ∑ k ∈ Finset.range n, c k :=
    Finset.sum_congr rfl fun k hk ↦ by simp [c', Finset.mem_range.mp hk]
  have hsd : ∑ k ∈ Finset.range n, d' k = ∑ k ∈ Finset.range n, d k :=
    Finset.sum_congr rfl fun k hk ↦ by simp [d', Finset.mem_range.mp hk]
  rw [he'0, hsc, hsd] at hgron
  have hen : e n ≤ e' n := by simp [e']
  exact hen.trans hgron

private lemma le_of_general_switched_perturbation {e d f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    {n : ℕ} (hstep : ∀ i < n, e (i + 1) ≤ f i * e i + d i) :
    e n ≤ (∏ i ∈ Finset.Ico 0 n, f i) * e 0 +
      ∑ i ∈ Finset.range n, (∏ l ∈ Finset.Ico (i + 1) n, f l) * d i := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h1 := hstep n (Nat.lt_succ_self n)
      have h2 := ih fun i hi ↦ hstep i (hi.trans (Nat.lt_succ_self n))
      have hp0 : ∏ i ∈ Finset.Ico 0 (n + 1), f i = f n * ∏ i ∈ Finset.Ico 0 n, f i := by
        rw [Nat.Ico_zero_eq_range, Finset.prod_range_succ, Nat.Ico_zero_eq_range, mul_comm]
      have hsum : ∑ i ∈ Finset.range (n + 1), (∏ l ∈ Finset.Ico (i + 1) (n + 1), f l) * d i =
          f n * (∑ i ∈ Finset.range n, (∏ l ∈ Finset.Ico (i + 1) n, f l) * d i) + d n := by
        rw [Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, one_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_le : i + 1 ≤ n := Finset.mem_range.mp hi
        have hsp : Finset.Ico (i + 1) (n + 1) = insert n (Finset.Ico (i + 1) n) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hsp, Finset.prod_insert (by simp)]; ring
      calc
        e (n + 1) ≤ f n * e n + d n := h1
        _ ≤ f n * ((∏ i ∈ Finset.Ico 0 n, f i) * e 0 +
              ∑ i ∈ Finset.range n, (∏ l ∈ Finset.Ico (i + 1) n, f l) * d i) + d n := by
            linarith [mul_le_mul_of_nonneg_left h2 (hf n)]
        _ = (∏ i ∈ Finset.Ico 0 (n + 1), f i) * e 0 +
              ∑ i ∈ Finset.range (n + 1), (∏ l ∈ Finset.Ico (i + 1) (n + 1), f l) * d i := by
            rw [hp0, hsum]; ring

private lemma block_induction_of_step {e : ℕ → ℝ} {B₀ : ℕ → ℝ} {B : ℝ}
    (hB : ∀ q, B₀ q ≤ B) (h0 : e 0 ≤ B₀ 0)
    (hstep : ∀ j, (∀ i ≤ j, e i ≤ B) → e (j + 1) ≤ B₀ (j + 1)) (q : ℕ) :
    e q ≤ B₀ q := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
      cases q with
      | zero => exact h0
      | succ j => exact hstep j fun i hi ↦ (ih i (Nat.lt_succ_of_le hi)).trans (hB i)

end ScalarHelpers

section PeriodicEulerDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Forward-Euler trajectory $x_{k+1} = x_k + h F(k, x_k)$ of a time-dependent vector field
$F : \mathbb{N} \to E \to E$ starting from $x_0 \in E$ with step size $h \in \mathbb{R}$. -/
@[expose] def periodicStepEuler (F : ℕ → E → E) (h : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 =>
      let x := periodicStepEuler F h x₀ k
      x + h • F k x

/-- Definitional equation for `PaperLib.Dynamics.periodicStepEuler`. -/
lemma periodicStepEuler_def (F : ℕ → E → E) (h : ℝ) (x₀ : E) :
    periodicStepEuler F h x₀ = fun k ↦ match k with
      | 0 => x₀
      | k + 1 =>
          let x := periodicStepEuler F h x₀ k
          x + h • F k x := by
  funext k; cases k <;> rfl

/-- Initial value of `PaperLib.Dynamics.periodicStepEuler` at $k = 0$. -/
@[simp, grind =]
lemma periodicStepEuler_zero (F : ℕ → E → E) (h : ℝ) (x₀ : E) :
    periodicStepEuler F h x₀ 0 = x₀ := rfl

/-- One-step recursion for `PaperLib.Dynamics.periodicStepEuler` at $k + 1$. -/
@[simp, grind =]
lemma periodicStepEuler_succ (F : ℕ → E → E) (h : ℝ) (x₀ : E) (k : ℕ) :
    periodicStepEuler F h x₀ (k + 1) =
      periodicStepEuler F h x₀ k + h • F k (periodicStepEuler F h x₀ k) := rfl

/-- Period-$m$ averaged vector field $\bar{F}(x) = \frac{1}{m} \sum_{r = 0}^{m - 1} F(r, x)$. -/
@[expose] noncomputable def averagedDrift (F : ℕ → E → E) (m : ℕ) (x : E) : E :=
  (1 / (m : ℝ)) • ∑ r ∈ Finset.range m, F r x

/-- Definitional unfolding of `PaperLib.Dynamics.averagedDrift`. -/
lemma averagedDrift_def (F : ℕ → E → E) (m : ℕ) (x : E) :
    averagedDrift F m x = (1 / (m : ℝ)) • ∑ r ∈ Finset.range m, F r x := rfl

/-- Evaluation of `PaperLib.Dynamics.averagedDrift`. -/
@[simp, grind =]
lemma averagedDrift_apply (F : ℕ → E → E) (m : ℕ) (x : E) :
    averagedDrift F m x = (1 / (m : ℝ)) • ∑ r ∈ Finset.range m, F r x := rfl

/-- Forward-Euler trajectory $\bar{x}_{k+1} = \bar{x}_k + h \bar{F}(\bar{x}_k)$ of the
period-$m$ averaged vector field starting from $x_0 \in E$ with step size $h \in \mathbb{R}$. -/
@[expose] noncomputable def averagedStepEuler (F : ℕ → E → E) (m : ℕ) (h : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 =>
      let x := averagedStepEuler F m h x₀ k
      x + h • averagedDrift F m x

/-- Definitional equation for `PaperLib.Dynamics.averagedStepEuler`. -/
lemma averagedStepEuler_def (F : ℕ → E → E) (m : ℕ) (h : ℝ) (x₀ : E) :
    averagedStepEuler F m h x₀ = fun k ↦ match k with
      | 0 => x₀
      | k + 1 =>
          let x := averagedStepEuler F m h x₀ k
          x + h • averagedDrift F m x := by
  funext k; cases k <;> rfl

/-- Initial value of `PaperLib.Dynamics.averagedStepEuler` at $k = 0$. -/
@[simp, grind =]
lemma averagedStepEuler_zero (F : ℕ → E → E) (m : ℕ) (h : ℝ) (x₀ : E) :
    averagedStepEuler F m h x₀ 0 = x₀ := rfl

/-- One-step recursion for `PaperLib.Dynamics.averagedStepEuler` at $k + 1$. -/
@[simp, grind =]
lemma averagedStepEuler_succ (F : ℕ → E → E) (m : ℕ) (h : ℝ) (x₀ : E) (k : ℕ) :
    averagedStepEuler F m h x₀ (k + 1) =
      averagedStepEuler F m h x₀ k + h • averagedDrift F m (averagedStepEuler F m h x₀ k) :=
  rfl

/-- Uniform norm bound $\|\bar{F}(x)\| \le M$ inherited by `PaperLib.Dynamics.averagedDrift` from a
uniform bound $\|F(r, x)\| \le M$ for $r < m$. -/
theorem norm_averagedDrift_le {F : ℕ → E → E} {m : ℕ} {M : ℝ} {x : E}
    (hm : 1 ≤ m) (hbound : ∀ r < m, ‖F r x‖ ≤ M) :
    ‖averagedDrift F m x‖ ≤ M := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [averagedDrift_def, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hsum : ‖∑ r ∈ Finset.range m, F r x‖ ≤ (m : ℝ) * M :=
    (norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun r hr ↦ hbound r (Finset.mem_range.mp hr)).trans (by simp))
  calc
    1 / (m : ℝ) * ‖∑ r ∈ Finset.range m, F r x‖ ≤ 1 / (m : ℝ) * ((m : ℝ) * M) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = M := by field_simp [hm_pos.ne']

/-- Lipschitz bound $\|\bar{F}(x) - \bar{F}(y)\| \le L \|x - y\|$ inherited by
`PaperLib.Dynamics.averagedDrift` from a uniform Lipschitz bound on $F(r, \cdot)$ for $r < m$. -/
theorem norm_averagedDrift_sub_le {F : ℕ → E → E} {m : ℕ} {L : ℝ} {x y : E}
    (hm : 1 ≤ m) (hlip : ∀ r < m, ‖F r x - F r y‖ ≤ L * ‖x - y‖) :
    ‖averagedDrift F m x - averagedDrift F m y‖ ≤ L * ‖x - y‖ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [averagedDrift_def, averagedDrift_def, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
  have hsum : ‖∑ r ∈ Finset.range m, (F r x - F r y)‖ ≤ (m : ℝ) * (L * ‖x - y‖) :=
    (norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun r hr ↦ hlip r (Finset.mem_range.mp hr)).trans (by simp))
  calc
    1 / (m : ℝ) * ‖∑ r ∈ Finset.range m, (F r x - F r y)‖
      ≤ 1 / (m : ℝ) * ((m : ℝ) * (L * ‖x - y‖)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = L * ‖x - y‖ := by field_simp [hm_pos.ne']

end PeriodicEulerDefs

section BlockEstimates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- General intra-block drift and ball-invariance estimate for an arbitrary forward-Euler recursion
$x_{j+1} = x_j + h g(j, x_j)$ bounded by $M$ on $\mathrm{Metric.closedBall}\,x_c\,R$. -/
theorem norm_euler_rec_sub_block_start_le {x : ℕ → E} {g : ℕ → E → E}
    {k₀ r : ℕ} {h R M : ℝ} {x_c : E}
    (hh : 0 ≤ h) (hM : 0 ≤ M)
    (hrec : ∀ j, x (j + 1) = x j + h • g j (x j))
    (hbound : ∀ j, ∀ z ∈ Metric.closedBall x_c R, ‖g j z‖ ≤ M)
    (hr_rad : ‖x k₀ - x_c‖ + (r : ℝ) * h * M ≤ R) :
    ‖x (k₀ + r) - x k₀‖ ≤ (r : ℝ) * h * M ∧ x (k₀ + r) ∈ Metric.closedBall x_c R := by
  induction r with
  | zero =>
      simp only [sub_self, norm_zero, Nat.cast_zero, zero_mul, le_refl, true_and,
        add_zero] at hr_rad ⊢
      rwa [Metric.mem_closedBall, dist_eq_norm]
  | succ r ih =>
      have hr_rad' : ‖x k₀ - x_c‖ + (r : ℝ) * h * M ≤ R := by
        have : 0 ≤ h * M := mul_nonneg hh hM; push_cast at hr_rad; linarith
      obtain ⟨ih_norm, ih_mem⟩ := ih hr_rad'
      have hdiff : x (k₀ + (r + 1)) - x k₀ =
          (x (k₀ + r) - x k₀) + h • g (k₀ + r) (x (k₀ + r)) := by
        rw [← Nat.add_assoc, hrec]; abel
      have hnorm : ‖x (k₀ + (r + 1)) - x k₀‖ ≤ ((r + 1 : ℕ) : ℝ) * h * M := by
        calc
          ‖x (k₀ + (r + 1)) - x k₀‖
            ≤ ‖x (k₀ + r) - x k₀‖ + ‖h • g (k₀ + r) (x (k₀ + r))‖ := by
              rw [hdiff]; exact norm_add_le _ _
          _ ≤ (r : ℝ) * h * M + h * M := by
              rw [norm_smul, Real.norm_of_nonneg hh]
              exact add_le_add ih_norm
                (mul_le_mul_of_nonneg_left (hbound (k₀ + r) _ ih_mem) hh)
          _ = ((r + 1 : ℕ) : ℝ) * h * M := by push_cast; ring
      refine ⟨hnorm, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      have htri : ‖x (k₀ + (r + 1)) - x_c‖ ≤
          ‖x (k₀ + (r + 1)) - x k₀‖ + ‖x k₀ - x_c‖ := by
        simpa using norm_add_le (x (k₀ + (r + 1)) - x k₀) (x k₀ - x_c)
      linarith

private lemma periodicStepEuler_add_eq (F : ℕ → E → E) (h : ℝ) (x₀ : E) (k₀ r : ℕ) :
    periodicStepEuler F h x₀ (k₀ + r) =
      periodicStepEuler F h x₀ k₀ +
        h • ∑ j ∈ Finset.range r, F (k₀ + j) (periodicStepEuler F h x₀ (k₀ + j)) := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [← Nat.add_assoc, periodicStepEuler_succ]; nth_rw 1 [ih]
      rw [Finset.sum_range_succ, smul_add, add_assoc]

private lemma averagedStepEuler_add_eq (F : ℕ → E → E) (m : ℕ) (h : ℝ) (x₀ : E) (k₀ r : ℕ) :
    averagedStepEuler F m h x₀ (k₀ + r) =
      averagedStepEuler F m h x₀ k₀ +
        h • ∑ j ∈ Finset.range r, averagedDrift F m (averagedStepEuler F m h x₀ (k₀ + j)) := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [← Nat.add_assoc, averagedStepEuler_succ]; nth_rw 1 [ih]
      rw [Finset.sum_range_succ, smul_add, add_assoc]

private lemma periodicStepEuler_shift (F : ℕ → E → E) (h : ℝ) (x₀ : E) (k₀ r : ℕ) :
    periodicStepEuler F h x₀ (k₀ + r) =
      periodicStepEuler (fun j x ↦ F (k₀ + j) x) h (periodicStepEuler F h x₀ k₀) r := by
  induction r with
  | zero => simp
  | succ r ih => rw [← Nat.add_assoc, periodicStepEuler_succ, periodicStepEuler_succ, ih]

/-- Identification of `PaperLib.Dynamics.averagedStepEuler` at $k_0 + r$ with the $r$-fold iterate
of the autonomous averaged Euler map $\Phi_h(x) = x + h \bar{F}(x)$ applied to
`averagedStepEuler F m h x₀ k₀`. -/
theorem averagedStepEuler_add_eq_iterate (F : ℕ → E → E) (m : ℕ) (h : ℝ) (x₀ : E)
    (k₀ r : ℕ) :
    averagedStepEuler F m h x₀ (k₀ + r) =
      (fun x ↦ x + h • averagedDrift F m x)^[r] (averagedStepEuler F m h x₀ k₀) := by
  induction r with
  | zero => simp
  | succ r ih => rw [← Nat.add_assoc, averagedStepEuler_succ, Function.iterate_succ_apply', ih]

/-- Intra-block drift bound for `PaperLib.Dynamics.periodicStepEuler`: starting at $k_0$ with room
$\|x_{k_0} - x_c\| + r h M \le R$ inside $\mathrm{Metric.closedBall}\,x_c\,R$, the trajectory
remains in $\mathrm{Metric.closedBall}\,x_c\,R$ and moves by at most $r h M$. -/
theorem norm_periodicStepEuler_sub_block_start_le
    {F : ℕ → E → E} {k₀ r : ℕ} {h R M : ℝ} {x_c x₀ : E}
    (hh : 0 ≤ h) (hM : 0 ≤ M)
    (hbound : ∀ k, ∀ x ∈ Metric.closedBall x_c R, ‖F k x‖ ≤ M)
    (hr_rad : ‖periodicStepEuler F h x₀ k₀ - x_c‖ + (r : ℝ) * h * M ≤ R) :
    ‖periodicStepEuler F h x₀ (k₀ + r) - periodicStepEuler F h x₀ k₀‖ ≤ (r : ℝ) * h * M ∧
      periodicStepEuler F h x₀ (k₀ + r) ∈ Metric.closedBall x_c R :=
  norm_euler_rec_sub_block_start_le hh hM (periodicStepEuler_succ F h x₀) hbound hr_rad

/-- Intra-block drift bound for `PaperLib.Dynamics.averagedStepEuler`: starting at $k_0$ with room
$\|\bar{x}_{k_0} - x_c\| + r h M \le R$ inside $\mathrm{Metric.closedBall}\,x_c\,R$, the averaged
trajectory remains in $\mathrm{Metric.closedBall}\,x_c\,R$ and moves by at most $r h M$. -/
theorem norm_averagedStepEuler_sub_block_start_le
    {F : ℕ → E → E} {m k₀ r : ℕ} {h R M : ℝ} {x_c x₀ : E}
    (hm : 1 ≤ m) (hh : 0 ≤ h) (hM : 0 ≤ M)
    (hbound : ∀ j < m, ∀ x ∈ Metric.closedBall x_c R, ‖F j x‖ ≤ M)
    (hr_rad : ‖averagedStepEuler F m h x₀ k₀ - x_c‖ + (r : ℝ) * h * M ≤ R) :
    ‖averagedStepEuler F m h x₀ (k₀ + r) - averagedStepEuler F m h x₀ k₀‖ ≤ (r : ℝ) * h * M ∧
      averagedStepEuler F m h x₀ (k₀ + r) ∈ Metric.closedBall x_c R :=
  norm_euler_rec_sub_block_start_le hh hM (averagedStepEuler_succ F m h x₀)
    (fun _ x hx ↦ norm_averagedDrift_le hm fun j hj ↦ hbound j hj x hx) hr_rad

private lemma sum_two_mul_range_le_sq (m : ℕ) :
    ∑ r ∈ Finset.range m, (2 * (r : ℝ)) ≤ (m : ℝ) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ]; push_cast; nlinarith

/-- Single-block periodic averaging error bound over $m$ steps from $k_0$ to $k_0 + m$:
$\|x_{k_0 + m} - \bar{x}_{k_0 + m}\| \le (1 + m L h) \|x_{k_0} - \bar{x}_{k_0}\| + L M m^2 h^2$. -/
theorem norm_periodicStepEuler_block_sub_averaged_le
    {F : ℕ → E → E} {m k₀ : ℕ} {h R M L : ℝ} {x_c x₀ xbar₀ : E}
    (hm : 1 ≤ m) (hper : ∀ k x, F (k + m) x = F k x)
    (hh : 0 ≤ h) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hbound : ∀ k, ∀ x ∈ Metric.closedBall x_c R, ‖F k x‖ ≤ M)
    (hlip : ∀ k, ∀ x ∈ Metric.closedBall x_c R, ∀ y ∈ Metric.closedBall x_c R,
      ‖F k x - F k y‖ ≤ L * ‖x - y‖)
    (hx_rad : ‖periodicStepEuler F h x₀ k₀ - x_c‖ + (m : ℝ) * h * M ≤ R)
    (hxbar_rad : ‖averagedStepEuler F m h xbar₀ k₀ - x_c‖ + (m : ℝ) * h * M ≤ R) :
    ‖periodicStepEuler F h x₀ (k₀ + m) - averagedStepEuler F m h xbar₀ (k₀ + m)‖ ≤
      (1 + (m : ℝ) * L * h) * ‖periodicStepEuler F h x₀ k₀ - averagedStepEuler F m h xbar₀ k₀‖ +
        L * M * (m : ℝ) ^ 2 * h ^ 2 := by
  let xk := periodicStepEuler F h x₀ k₀
  let xbark := averagedStepEuler F m h xbar₀ k₀
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hxbark_mem : xbark ∈ Metric.closedBall x_c R := by
    dsimp [xbark]; rw [Metric.mem_closedBall, dist_eq_norm]
    have : 0 ≤ (m : ℝ) * h * M := by positivity
    linarith
  have havg_sum :
      ∑ r ∈ Finset.range m, F (k₀ + r) xbark = ∑ _r ∈ Finset.range m, averagedDrift F m xbark := by
    have hico := sum_Ico_eq_sum_range_of_periodic (g := fun k ↦ F k xbark) hm
      (fun k ↦ hper k xbark) k₀
    have hsh :
        ∑ r ∈ Finset.range m, F (k₀ + r) xbark = ∑ k ∈ Finset.Ico k₀ (k₀ + m), F k xbark := by
      rw [Finset.sum_Ico_eq_sum_range]; simp
    rw [hsh, hico, averagedDrift_def, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_one_div_cancel hm_pos.ne', one_smul]
  have hdecomp :
      periodicStepEuler F h x₀ (k₀ + m) - averagedStepEuler F m h xbar₀ (k₀ + m) =
        (xk - xbark) +
          h • ∑ r ∈ Finset.range m,
            (F (k₀ + r) (periodicStepEuler F h x₀ (k₀ + r)) - F (k₀ + r) xbark) +
          h • ∑ r ∈ Finset.range m,
            (averagedDrift F m xbark -
              averagedDrift F m (averagedStepEuler F m h xbar₀ (k₀ + r))) := by
    rw [periodicStepEuler_add_eq, averagedStepEuler_add_eq, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, havg_sum, smul_sub, smul_sub]; abel
  have hterm1 :
      ‖∑ r ∈ Finset.range m,
          (F (k₀ + r) (periodicStepEuler F h x₀ (k₀ + r)) - F (k₀ + r) xbark)‖ ≤
        ∑ r ∈ Finset.range m, (L * ‖xk - xbark‖ + L * M * h * (r : ℝ)) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ ?_)
    have hr_le : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hr).le
    have hr_sub : (r : ℝ) * h * M ≤ (m : ℝ) * h * M := by gcongr
    obtain ⟨hx_step, hx_mem⟩ :=
      norm_periodicStepEuler_sub_block_start_le hh hM hbound (by linarith)
    have htri : ‖periodicStepEuler F h x₀ (k₀ + r) - xbark‖ ≤ (r : ℝ) * h * M + ‖xk - xbark‖ := by
      calc
        ‖periodicStepEuler F h x₀ (k₀ + r) - xbark‖
          ≤ ‖periodicStepEuler F h x₀ (k₀ + r) - xk‖ + ‖xk - xbark‖ := by
            simpa using norm_add_le (periodicStepEuler F h x₀ (k₀ + r) - xk) (xk - xbark)
        _ ≤ (r : ℝ) * h * M + ‖xk - xbark‖ := by gcongr
    calc
      ‖F (k₀ + r) (periodicStepEuler F h x₀ (k₀ + r)) - F (k₀ + r) xbark‖
        ≤ L * ‖periodicStepEuler F h x₀ (k₀ + r) - xbark‖ := hlip (k₀ + r) _ hx_mem _ hxbark_mem
      _ ≤ L * ((r : ℝ) * h * M + ‖xk - xbark‖) := mul_le_mul_of_nonneg_left htri hL
      _ = L * ‖xk - xbark‖ + L * M * h * (r : ℝ) := by ring
  have hterm2 :
      ‖∑ r ∈ Finset.range m,
          (averagedDrift F m xbark -
            averagedDrift F m (averagedStepEuler F m h xbar₀ (k₀ + r)))‖ ≤
        ∑ r ∈ Finset.range m, (L * M * h * (r : ℝ)) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ ?_)
    have hr_le : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hr).le
    have hr_sub : (r : ℝ) * h * M ≤ (m : ℝ) * h * M := by gcongr
    obtain ⟨hxbar_step, hxbar_r_mem⟩ := norm_averagedStepEuler_sub_block_start_le hm hh hM
      (fun j _ x hx ↦ hbound j x hx) (by linarith)
    calc
      ‖averagedDrift F m xbark - averagedDrift F m (averagedStepEuler F m h xbar₀ (k₀ + r))‖
        ≤ L * ‖xbark - averagedStepEuler F m h xbar₀ (k₀ + r)‖ :=
            norm_averagedDrift_sub_le hm (fun j _ ↦ hlip j _ hxbark_mem _ hxbar_r_mem)
      _ = L * ‖averagedStepEuler F m h xbar₀ (k₀ + r) - xbark‖ := by rw [norm_sub_rev]
      _ ≤ L * ((r : ℝ) * h * M) := mul_le_mul_of_nonneg_left hxbar_step hL
      _ = L * M * h * (r : ℝ) := by ring
  have hsum_comb :
      h * (∑ r ∈ Finset.range m, (L * ‖xk - xbark‖ + L * M * h * (r : ℝ)) +
        ∑ r ∈ Finset.range m, (L * M * h * (r : ℝ))) ≤
        (m : ℝ) * L * h * ‖xk - xbark‖ + L * M * (m : ℝ) ^ 2 * h ^ 2 := by
    have hadd :
        (∑ r ∈ Finset.range m, (L * ‖xk - xbark‖ + L * M * h * (r : ℝ)) +
          ∑ r ∈ Finset.range m, (L * M * h * (r : ℝ))) =
          (m : ℝ) * (L * ‖xk - xbark‖) + (L * M * h) * ∑ r ∈ Finset.range m, (2 * (r : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      have hpt :
          ∑ r ∈ Finset.range m,
              (L * ‖xk - xbark‖ + L * M * h * (r : ℝ) + L * M * h * (r : ℝ)) =
            ∑ r ∈ Finset.range m, (L * ‖xk - xbark‖ + (L * M * h) * (2 * (r : ℝ))) :=
        Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Finset.mul_sum]
    rw [hadd]
    have hsq := sum_two_mul_range_le_sq m
    have : 0 ≤ L * M * h := by positivity
    calc
      h * ((m : ℝ) * (L * ‖xk - xbark‖) + (L * M * h) * ∑ r ∈ Finset.range m, (2 * (r : ℝ)))
        ≤ h * ((m : ℝ) * (L * ‖xk - xbark‖) + (L * M * h) * (m : ℝ) ^ 2) := by gcongr
      _ = (m : ℝ) * L * h * ‖xk - xbark‖ + L * M * (m : ℝ) ^ 2 * h ^ 2 := by ring
  calc
    ‖periodicStepEuler F h x₀ (k₀ + m) - averagedStepEuler F m h xbar₀ (k₀ + m)‖
      ≤ ‖xk - xbark‖ +
          ‖h • ∑ r ∈ Finset.range m,
            (F (k₀ + r) (periodicStepEuler F h x₀ (k₀ + r)) - F (k₀ + r) xbark)‖ +
          ‖h • ∑ r ∈ Finset.range m,
            (averagedDrift F m xbark -
              averagedDrift F m (averagedStepEuler F m h xbar₀ (k₀ + r)))‖ := by
        rw [hdecomp]
        exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ ‖xk - xbark‖ +
          h * (∑ r ∈ Finset.range m, (L * ‖xk - xbark‖ + L * M * h * (r : ℝ)) +
            ∑ r ∈ Finset.range m, (L * M * h * (r : ℝ))) := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hh]
        linarith [mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hh]
    _ ≤ (1 + (m : ℝ) * L * h) * ‖xk - xbark‖ + L * M * (m : ℝ) ^ 2 * h ^ 2 := by linarith

omit [NormedSpace ℝ E] in
private lemma norm_iterate_sub_le_of_contractive {Φ : E → E} {s : Set E} {q : ℝ}
    (hq : 0 ≤ q) (hinv : ∀ x ∈ s, Φ x ∈ s)
    (hcontr : ∀ x ∈ s, ∀ y ∈ s, ‖Φ x - Φ y‖ ≤ q * ‖x - y‖) :
    ∀ r : ℕ, (∀ x ∈ s, Φ^[r] x ∈ s) ∧
      (∀ x ∈ s, ∀ y ∈ s, ‖Φ^[r] x - Φ^[r] y‖ ≤ q ^ r * ‖x - y‖)
  | 0 => ⟨fun _ hx ↦ hx, fun x _ y _ ↦ by simp⟩
  | r + 1 => by
      obtain ⟨ih_inv, ih_contr⟩ := norm_iterate_sub_le_of_contractive hq hinv hcontr r
      refine ⟨fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
      · rw [Function.iterate_succ_apply']; exact hinv _ (ih_inv x hx)
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        calc
          ‖Φ (Φ^[r] x) - Φ (Φ^[r] y)‖ ≤ q * ‖Φ^[r] x - Φ^[r] y‖ :=
              hcontr _ (ih_inv x hx) _ (ih_inv y hy)
          _ ≤ q * (q ^ r * ‖x - y‖) := mul_le_mul_of_nonneg_left (ih_contr x hx y hy) hq
          _ = q ^ (r + 1) * ‖x - y‖ := by rw [pow_succ', mul_assoc]

/-- Single-block periodic averaging error bound over $m$ steps when the averaged Euler map
$\Phi_h(x) = x + h \bar{F}(x)$ maps $\mathrm{Metric.closedBall}\,x_c\,R$ into itself and is
$q$-Lipschitz there:
$\|x_{k_0 + m} - \bar{x}_{k_0 + m}\| \le q^m \|x_{k_0} - \bar{x}_{k_0}\| + L M m^2 h^2$. -/
theorem norm_periodicStepEuler_block_sub_averaged_le_of_contractive
    {F : ℕ → E → E} {m k₀ : ℕ} {h R M L q : ℝ} {x_c x₀ xbar₀ : E}
    (hm : 1 ≤ m) (hper : ∀ k x, F (k + m) x = F k x)
    (hh : 0 ≤ h) (hM : 0 ≤ M) (hL : 0 ≤ L) (hq : 0 ≤ q)
    (hbound : ∀ k, ∀ x ∈ Metric.closedBall x_c R, ‖F k x‖ ≤ M)
    (hlip : ∀ k, ∀ x ∈ Metric.closedBall x_c R, ∀ y ∈ Metric.closedBall x_c R,
      ‖F k x - F k y‖ ≤ L * ‖x - y‖)
    (hinv : ∀ x ∈ Metric.closedBall x_c R, x + h • averagedDrift F m x ∈ Metric.closedBall x_c R)
    (hcontr : ∀ x ∈ Metric.closedBall x_c R, ∀ y ∈ Metric.closedBall x_c R,
      ‖(x + h • averagedDrift F m x) - (y + h • averagedDrift F m y)‖ ≤ q * ‖x - y‖)
    (hx_rad : ‖periodicStepEuler F h x₀ k₀ - x_c‖ + (m : ℝ) * h * M ≤ R)
    (hxbar_mem : averagedStepEuler F m h xbar₀ k₀ ∈ Metric.closedBall x_c R) :
    ‖periodicStepEuler F h x₀ (k₀ + m) - averagedStepEuler F m h xbar₀ (k₀ + m)‖ ≤
      q ^ m * ‖periodicStepEuler F h x₀ k₀ - averagedStepEuler F m h xbar₀ k₀‖ +
        L * M * (m : ℝ) ^ 2 * h ^ 2 := by
  let xk := periodicStepEuler F h x₀ k₀
  let xbark := averagedStepEuler F m h xbar₀ k₀
  let Φ : E → E := fun x ↦ x + h • averagedDrift F m x
  have hxk_mem : xk ∈ Metric.closedBall x_c R := by
    dsimp [xk]; rw [Metric.mem_closedBall, dist_eq_norm]
    have : 0 ≤ (m : ℝ) * h * M := by positivity
    linarith
  have havg_shift : averagedDrift (fun r x ↦ F (k₀ + r) x) m = averagedDrift F m := by
    funext x; rw [averagedDrift_def, averagedDrift_def]; congr 1
    have hico := sum_Ico_eq_sum_range_of_periodic (g := fun k ↦ F k x) hm (fun k ↦ hper k x) k₀
    rw [Finset.sum_Ico_eq_sum_range] at hico; simpa using hico
  have hbase := norm_periodicStepEuler_block_sub_averaged_le
    (F := fun r x ↦ F (k₀ + r) x) (k₀ := 0) (x₀ := xk) (xbar₀ := xk)
    hm (fun k x ↦ by simpa [Nat.add_assoc, Nat.add_right_comm] using hper (k₀ + k) x)
    hh hM hL (fun k x hx ↦ hbound (k₀ + k) x hx) (fun k x hx y hy ↦ hlip (k₀ + k) x hx y hy)
    (by simpa using hx_rad) (by simpa using hx_rad)
  simp only [periodicStepEuler_zero, averagedStepEuler_zero, sub_self, norm_zero,
    mul_zero, zero_add] at hbase
  rw [← periodicStepEuler_shift] at hbase
  have hΦ_xk : averagedStepEuler (fun r x ↦ F (k₀ + r) x) m h xk m = Φ^[m] xk := by
    have h1 := averagedStepEuler_add_eq_iterate (fun r x ↦ F (k₀ + r) x) m h xk 0 m
    simp only [Nat.zero_add, averagedStepEuler_zero, havg_shift] at h1
    exact h1
  rw [hΦ_xk] at hbase
  have hΦ_xbark : averagedStepEuler F m h xbar₀ (k₀ + m) = Φ^[m] xbark :=
    averagedStepEuler_add_eq_iterate F m h xbar₀ k₀ m
  have hiter := (norm_iterate_sub_le_of_contractive hq hinv hcontr m).2 xk hxk_mem xbark hxbar_mem
  calc
    ‖periodicStepEuler F h x₀ (k₀ + m) - averagedStepEuler F m h xbar₀ (k₀ + m)‖
      ≤ ‖periodicStepEuler F h x₀ (k₀ + m) - Φ^[m] xk‖ +
          ‖Φ^[m] xk - averagedStepEuler F m h xbar₀ (k₀ + m)‖ := by
        simpa using norm_add_le
          (periodicStepEuler F h x₀ (k₀ + m) - Φ^[m] xk)
          (Φ^[m] xk - averagedStepEuler F m h xbar₀ (k₀ + m))
    _ ≤ L * M * (m : ℝ) ^ 2 * h ^ 2 + q ^ m * ‖xk - xbark‖ := by
        rw [hΦ_xbark]; exact add_le_add hbase hiter
    _ = q ^ m * ‖xk - xbark‖ + L * M * (m : ℝ) ^ 2 * h ^ 2 := by ring

omit [NormedSpace ℝ E] in
/-- Extension of an exponential-plus-$O(h)$ block-endpoint bound at multiples $q m$ to every
step $k \in \mathbb{N}$ via intra-block drift bounds on $x$ and $\bar{x}$, preserving
membership in $\mathrm{Metric.closedBall}\,x_c\,R$. -/
theorem block_decay_to_all_steps {x xbar : ℕ → E} {m : ℕ}
    {R M lam h h₀ A B : ℝ} {x_c x₀ xbar₀ : E}
    (hm : 1 ≤ m) (hM : 0 ≤ M) (hlam : 0 < lam)
    (hh : 0 ≤ h) (hh_le : h ≤ h₀) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx_drift : ∀ (k₀ r : ℕ), ‖x k₀ - x_c‖ + (r : ℝ) * h * M ≤ R →
      ‖x (k₀ + r) - x k₀‖ ≤ (r : ℝ) * h * M ∧ x (k₀ + r) ∈ Metric.closedBall x_c R)
    (hxbar_drift : ∀ (k₀ r : ℕ), ‖xbar k₀ - x_c‖ + (r : ℝ) * h * M ≤ R →
      ‖xbar (k₀ + r) - xbar k₀‖ ≤ (r : ℝ) * h * M ∧ xbar (k₀ + r) ∈ Metric.closedBall x_c R)
    (hroom : ∀ j, ‖xbar j - x_c‖ +
      A * Real.exp ((m : ℝ) * lam * h₀) * ‖x₀ - xbar₀‖ + (B + 2 * M * (m : ℝ)) * h +
      (m : ℝ) * h * M ≤ R)
    (hblock : ∀ q, ‖x (q * m) - xbar (q * m)‖ ≤
      A * Real.exp (-((q : ℝ) * (m : ℝ) * lam * h)) * ‖x₀ - xbar₀‖ + B * h) (k : ℕ) :
    ‖x k - xbar k‖ ≤
        A * Real.exp ((m : ℝ) * lam * h₀ - lam * (k : ℝ) * h) * ‖x₀ - xbar₀‖ +
          (B + 2 * M * (m : ℝ)) * h ∧
      x k ∈ Metric.closedBall x_c R := by
  let q := k / m
  let r := k % m
  have hk_qr : q * m + r = k := Nat.div_add_mod' k m
  have hr_lt : r < m := Nat.mod_lt k (by omega)
  have hr_le : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hr_lt.le
  have hrm : (r : ℝ) * h * M ≤ (m : ℝ) * h * M := by gcongr
  have hh₀ : 0 ≤ h₀ := hh.trans hh_le
  have hexp_q : Real.exp (-((q : ℝ) * (m : ℝ) * lam * h)) ≤
      Real.exp ((m : ℝ) * lam * h₀) := by
    apply Real.exp_le_exp.mpr
    have : 0 ≤ (q : ℝ) * (m : ℝ) * lam * h := by positivity
    have : 0 ≤ (m : ℝ) * lam * h₀ := by positivity
    linarith
  have heq_C : ‖x (q * m) - xbar (q * m)‖ ≤
      A * Real.exp ((m : ℝ) * lam * h₀) * ‖x₀ - xbar₀‖ + (B + 2 * M * (m : ℝ)) * h := by
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hexp_q (norm_nonneg (x₀ - xbar₀))) hA
    have : 0 ≤ 2 * M * (m : ℝ) * h := by positivity
    linarith [hblock q, show (B + 2 * M * (m : ℝ)) * h = B * h + 2 * M * (m : ℝ) * h by ring]
  have hx_tri : ‖x (q * m) - x_c‖ ≤ ‖x (q * m) - xbar (q * m)‖ + ‖xbar (q * m) - x_c‖ := by
    simpa using norm_add_le (x (q * m) - xbar (q * m)) (xbar (q * m) - x_c)
  have hxbar_rad : ‖xbar (q * m) - x_c‖ + (r : ℝ) * h * M ≤ R := by
    have : 0 ≤ A * Real.exp ((m : ℝ) * lam * h₀) * ‖x₀ - xbar₀‖ + (B + 2 * M * (m : ℝ)) * h := by
      positivity
    linarith [hroom (q * m)]
  obtain ⟨hx_rem, hx_mem⟩ := hx_drift (q * m) r (by linarith [hroom (q * m)])
  obtain ⟨hxbar_rem, _⟩ := hxbar_drift (q * m) r hxbar_rad
  rw [hk_qr] at hx_rem hxbar_rem hx_mem
  refine ⟨?_, hx_mem⟩
  have hexp_k : Real.exp (-((q : ℝ) * (m : ℝ) * lam * h)) ≤
      Real.exp ((m : ℝ) * lam * h₀ - lam * (k : ℝ) * h) := by
    apply Real.exp_le_exp.mpr
    have hk_cast : (q : ℝ) * (m : ℝ) + (r : ℝ) = (k : ℝ) := by exact_mod_cast hk_qr
    have hr_bound : lam * (r : ℝ) * h ≤ (m : ℝ) * lam * h₀ := by
      calc
        lam * (r : ℝ) * h = (r : ℝ) * (lam * h) := by ring
        _ ≤ (m : ℝ) * (lam * h₀) := by gcongr
        _ = (m : ℝ) * lam * h₀ := by ring
    rw [← hk_cast]
    linarith [show -((q : ℝ) * (m : ℝ) * lam * h) =
      lam * (r : ℝ) * h - lam * ((q : ℝ) * (m : ℝ) + (r : ℝ)) * h by ring]
  have htri_k : ‖x k - xbar k‖ ≤
      ‖x k - x (q * m)‖ + ‖x (q * m) - xbar (q * m)‖ + ‖xbar (q * m) - xbar k‖ := by
    calc
      ‖x k - xbar k‖ = ‖(x k - x (q * m)) + (x (q * m) - xbar k)‖ := by congr 1; abel
      _ ≤ ‖x k - x (q * m)‖ + ‖x (q * m) - xbar k‖ := norm_add_le _ _
      _ = ‖x k - x (q * m)‖ + ‖(x (q * m) - xbar (q * m)) + (xbar (q * m) - xbar k)‖ := by
          congr 2; abel
      _ ≤ ‖x k - x (q * m)‖ + (‖x (q * m) - xbar (q * m)‖ + ‖xbar (q * m) - xbar k‖) := by
          gcongr; exact norm_add_le _ _
      _ = ‖x k - x (q * m)‖ + ‖x (q * m) - xbar (q * m)‖ + ‖xbar (q * m) - xbar k‖ := by ring
  rw [norm_sub_rev (xbar (q * m))] at htri_k
  have hmul_exp := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hexp_k (norm_nonneg (x₀ - xbar₀))) hA
  have : (r : ℝ) * h * M ≤ M * (m : ℝ) * h := by
    linarith [show (m : ℝ) * h * M = M * (m : ℝ) * h by ring]
  linarith [hblock q, show (B + 2 * M * (m : ℝ)) * h = B * h + 2 * M * (m : ℝ) * h by ring]

end BlockEstimates

section UnswitchedAveraging

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Finite-horizon $O(h)$ periodic averaging tracking**: for any $m$-periodic vector field
$F : \mathbb{N} \to E \to E$ bounded by $M$ and $L$-Lipschitz on
$\mathrm{Metric.closedBall}\,x_c\,R$, and any $0 \le k \le \lfloor T / h \rfloor$, the
forward-Euler trajectory $x_k$ and period-$m$ averaged Euler trajectory $\bar{x}_k$ starting at
$x_0$ satisfy $\|x_k - \bar{x}_k\| \le (\exp(L T) L T + 2) M m h$ and
$x_k \in \mathrm{Metric.closedBall}\,x_c\,R$. -/
theorem norm_periodicStepEuler_sub_averaged_le_of_le
    {F : ℕ → E → E} {m k : ℕ} {h T R M L : ℝ} {x_c x₀ : E}
    (hm : 1 ≤ m) (hper : ∀ j x, F (j + m) x = F j x)
    (hh₀ : 0 < h) (hT : 0 ≤ T) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hbound : ∀ j, ∀ x ∈ Metric.closedBall x_c R, ‖F j x‖ ≤ M)
    (hlip : ∀ j, ∀ x ∈ Metric.closedBall x_c R, ∀ y ∈ Metric.closedBall x_c R,
      ‖F j x - F j y‖ ≤ L * ‖x - y‖)
    (hroom : ‖x₀ - x_c‖ + T * M +
      (Real.exp (L * T) * L * T + 2) * M * (m : ℝ) * h ≤ R)
    (hk : k ≤ Nat.floor (T / h)) :
    ‖periodicStepEuler F h x₀ k - averagedStepEuler F m h x₀ k‖ ≤
        (Real.exp (L * T) * L * T + 2) * M * (m : ℝ) * h ∧
      periodicStepEuler F h x₀ k ∈ Metric.closedBall x_c R := by
  have hkT : (k : ℝ) * h ≤ T :=
    (le_div_iff₀ hh₀).mp ((Nat.le_floor_iff (div_nonneg hT hh₀.le)).mp hk)
  have hC_nn : 0 ≤ (Real.exp (L * T) * L * T + 2) * M * (m : ℝ) * h := by positivity
  have hxbar_all :
      ∀ j ≤ k, ‖averagedStepEuler F m h x₀ j - x_c‖ ≤ ‖x₀ - x_c‖ + (j : ℝ) * h * M := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
        have hj' : j ≤ k := Nat.le_of_succ_le hj
        have hmem_j : averagedStepEuler F m h x₀ j ∈ Metric.closedBall x_c R := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          have hjk : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hj'
          have : (j : ℝ) * h * M ≤ T * M := mul_le_mul_of_nonneg_right (by nlinarith) hM
          linarith [ih hj']
        have hF_le := norm_averagedDrift_le hm fun r _ ↦ hbound r _ hmem_j
        have hstep : ‖averagedStepEuler F m h x₀ (j + 1) - x_c‖ ≤
            ‖averagedStepEuler F m h x₀ j - x_c‖ + h * M := by
          rw [averagedStepEuler_succ, add_sub_right_comm]
          calc
            ‖(averagedStepEuler F m h x₀ j - x_c) +
                h • averagedDrift F m (averagedStepEuler F m h x₀ j)‖
              ≤ ‖averagedStepEuler F m h x₀ j - x_c‖ +
                  ‖h • averagedDrift F m (averagedStepEuler F m h x₀ j)‖ := norm_add_le _ _
            _ ≤ ‖averagedStepEuler F m h x₀ j - x_c‖ + h * M := by
                rw [norm_smul, Real.norm_of_nonneg hh₀.le]
                gcongr
        have ihj := ih hj'; push_cast; linarith
  let q := k / m
  let r := k % m
  have hk_qr : q * m + r = k := Nat.div_add_mod' k m
  have hr_lt : r < m := Nat.mod_lt k (by omega)
  let e : ℕ → ℝ := fun j ↦ ‖periodicStepEuler F h x₀ (j * m) - averagedStepEuler F m h x₀ (j * m)‖
  have he0 : e 0 = 0 := by simp [e]
  have hC_split : (Real.exp (L * T) * L * T + 2) * M * (m : ℝ) * h =
      Real.exp (L * T) * L * T * M * (m : ℝ) * h + 2 * M * (m : ℝ) * h := by ring
  have hblocks : ∀ j ≤ q, e j ≤ Real.exp (L * T) * L * T * M * (m : ℝ) * h := by
    intro j hj
    induction j using Nat.strong_induction_on with
    | ind j ih =>
        cases j with
        | zero => rw [he0]; positivity
        | succ j =>
            have hstep : ∀ i < j + 1,
                e (i + 1) ≤ (1 + (m : ℝ) * L * h) * e i + L * M * (m : ℝ) ^ 2 * h ^ 2 := by
              intro i hi
              have hi_q : i ≤ q := by omega
              have hi_e := ih i hi hi_q
              have hi1_le_k : (i + 1) * m ≤ k := by
                have : (i + 1) * m ≤ q * m :=
                  Nat.mul_le_mul_right m (Nat.succ_le_of_lt (hi.trans_le hj))
                omega
              have hi1_r : (((i + 1) * m : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hi1_le_k
              have hTM : (((i + 1) * m : ℕ) : ℝ) * h * M ≤ T * M :=
                mul_le_mul_of_nonneg_right (by nlinarith) hM
              have hcast : (((i + 1) * m : ℕ) : ℝ) * h * M =
                  ((i * m : ℕ) : ℝ) * h * M + (m : ℝ) * h * M := by push_cast; ring
              have him_le_k : i * m ≤ k :=
                (Nat.mul_le_mul_right m (Nat.le_succ i)).trans hi1_le_k
              have hxbar_i := hxbar_all (i * m) him_le_k
              have hx_tri : ‖periodicStepEuler F h x₀ (i * m) - x_c‖ ≤
                  e i + ‖averagedStepEuler F m h x₀ (i * m) - x_c‖ := by
                simpa [e] using norm_add_le
                  (periodicStepEuler F h x₀ (i * m) - averagedStepEuler F m h x₀ (i * m))
                  (averagedStepEuler F m h x₀ (i * m) - x_c)
              have he_le : e i ≤ (Real.exp (L * T) * L * T + 2) * M * (m : ℝ) * h := by
                have : 0 ≤ 2 * M * (m : ℝ) * h := by positivity
                linarith
              have hblk := norm_periodicStepEuler_block_sub_averaged_le
                (k₀ := i * m) hm hper hh₀.le hM hL hbound hlip (by linarith) (by linarith)
              have hmul_eq : i * m + m = (i + 1) * m := by ring
              simpa only [e, hmul_eq] using hblk
            have hgron := le_of_discrete_gronwall_le (e := e)
              (c := fun _ ↦ (m : ℝ) * L * h) (d := fun _ ↦ L * M * (m : ℝ) ^ 2 * h ^ 2)
              (by rw [he0]) (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity) hstep
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hgron
            rw [he0, zero_add] at hgron
            have hj1_le_k : (j + 1) * m ≤ k := by
              have : (j + 1) * m ≤ q * m := Nat.mul_le_mul_right m hj; omega
            have hj1_r : (((j + 1) * m : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hj1_le_k
            have hj1_T : ((j + 1 : ℕ) : ℝ) * ((m : ℝ) * h) ≤ T := by
              rw [show ((j + 1 : ℕ) : ℝ) * ((m : ℝ) * h) =
                (((j + 1) * m : ℕ) : ℝ) * h by push_cast; ring]
              nlinarith
            have hexp_le : Real.exp (((j + 1 : ℕ) : ℝ) * ((m : ℝ) * L * h)) ≤ Real.exp (L * T) := by
              apply Real.exp_le_exp.mpr
              rw [show ((j + 1 : ℕ) : ℝ) * ((m : ℝ) * L * h) =
                L * (((j + 1 : ℕ) : ℝ) * ((m : ℝ) * h)) by ring]
              exact mul_le_mul_of_nonneg_left hj1_T hL
            have hd_le : ((j + 1 : ℕ) : ℝ) * (L * M * (m : ℝ) ^ 2 * h ^ 2) ≤
                L * T * M * (m : ℝ) * h := by
              rw [show ((j + 1 : ℕ) : ℝ) * (L * M * (m : ℝ) ^ 2 * h ^ 2) =
                (((j + 1 : ℕ) : ℝ) * ((m : ℝ) * h)) * (L * M * (m : ℝ) * h) by ring]
              exact (mul_le_mul_of_nonneg_right hj1_T (by positivity)).trans_eq (by ring)
            calc
              e (j + 1) ≤ Real.exp (((j + 1 : ℕ) : ℝ) * ((m : ℝ) * L * h)) *
                  (((j + 1 : ℕ) : ℝ) * (L * M * (m : ℝ) ^ 2 * h ^ 2)) := hgron
              _ ≤ Real.exp (L * T) * (L * T * M * (m : ℝ) * h) :=
                  mul_le_mul hexp_le hd_le (by positivity) (Real.exp_pos _).le
              _ = Real.exp (L * T) * L * T * M * (m : ℝ) * h := by ring
  have heq_q := hblocks q le_rfl
  have hcast_k : ((q * m : ℕ) : ℝ) * h * M + (r : ℝ) * h * M ≤ T * M := by
    have hk_cast : ((q * m : ℕ) : ℝ) + (r : ℝ) = (k : ℝ) := by exact_mod_cast hk_qr
    have hk_h : ((q * m : ℕ) : ℝ) * h + (r : ℝ) * h ≤ T := by
      rw [← hk_cast] at hkT
      linarith [show ((q * m : ℕ) : ℝ) * h + (r : ℝ) * h =
        (((q * m : ℕ) : ℝ) + (r : ℝ)) * h by ring]
    linarith [mul_le_mul_of_nonneg_right hk_h hM,
      show (((q * m : ℕ) : ℝ) * h + (r : ℝ) * h) * M =
        ((q * m : ℕ) : ℝ) * h * M + (r : ℝ) * h * M by ring]
  have hqm_le_k : q * m ≤ k := Nat.div_mul_le_self k m
  have hxbar_qm := hxbar_all (q * m) hqm_le_k
  have hx_qm_tri : ‖periodicStepEuler F h x₀ (q * m) - x_c‖ ≤
      e q + ‖averagedStepEuler F m h x₀ (q * m) - x_c‖ := by
    simpa [e] using norm_add_le
      (periodicStepEuler F h x₀ (q * m) - averagedStepEuler F m h x₀ (q * m))
      (averagedStepEuler F m h x₀ (q * m) - x_c)
  have h2M_nn : 0 ≤ 2 * M * (m : ℝ) * h := by positivity
  have hx_r_rad : ‖periodicStepEuler F h x₀ (q * m) - x_c‖ + (r : ℝ) * h * M ≤ R := by
    linarith
  obtain ⟨hx_rem, hx_mem⟩ := norm_periodicStepEuler_sub_block_start_le hh₀.le hM hbound hx_r_rad
  obtain ⟨hxbar_rem, _⟩ := norm_averagedStepEuler_sub_block_start_le (x₀ := x₀) (k₀ := q * m)
    (r := r) hm hh₀.le hM (fun j _ x hx ↦ hbound j x hx) (by linarith)
  rw [hk_qr] at hx_rem hxbar_rem hx_mem
  refine ⟨?_, hx_mem⟩
  have hr_le_r : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hr_lt.le
  have hr_le_m : (r : ℝ) * h * M ≤ M * (m : ℝ) * h := by
    calc
      (r : ℝ) * h * M ≤ (m : ℝ) * h * M := by gcongr
      _ = M * (m : ℝ) * h := by ring
  have htri_k : ‖periodicStepEuler F h x₀ k - averagedStepEuler F m h x₀ k‖ ≤
      ‖periodicStepEuler F h x₀ k - periodicStepEuler F h x₀ (q * m)‖ + e q +
        ‖averagedStepEuler F m h x₀ (q * m) - averagedStepEuler F m h x₀ k‖ := by
    calc
      ‖periodicStepEuler F h x₀ k - averagedStepEuler F m h x₀ k‖
        = ‖(periodicStepEuler F h x₀ k - periodicStepEuler F h x₀ (q * m)) +
            (periodicStepEuler F h x₀ (q * m) - averagedStepEuler F m h x₀ k)‖ := by
          congr 1; abel
      _ ≤ ‖periodicStepEuler F h x₀ k - periodicStepEuler F h x₀ (q * m)‖ +
            ‖periodicStepEuler F h x₀ (q * m) - averagedStepEuler F m h x₀ k‖ := norm_add_le _ _
      _ = ‖periodicStepEuler F h x₀ k - periodicStepEuler F h x₀ (q * m)‖ +
            ‖(periodicStepEuler F h x₀ (q * m) - averagedStepEuler F m h x₀ (q * m)) +
              (averagedStepEuler F m h x₀ (q * m) - averagedStepEuler F m h x₀ k)‖ := by
          congr 2; abel
      _ ≤ ‖periodicStepEuler F h x₀ k - periodicStepEuler F h x₀ (q * m)‖ +
            (e q + ‖averagedStepEuler F m h x₀ (q * m) - averagedStepEuler F m h x₀ k‖) := by
          gcongr
          simpa [e] using norm_add_le
            (periodicStepEuler F h x₀ (q * m) - averagedStepEuler F m h x₀ (q * m))
            (averagedStepEuler F m h x₀ (q * m) - averagedStepEuler F m h x₀ k)
      _ = ‖periodicStepEuler F h x₀ k - periodicStepEuler F h x₀ (q * m)‖ + e q +
            ‖averagedStepEuler F m h x₀ (q * m) - averagedStepEuler F m h x₀ k‖ := by ring
  rw [norm_sub_rev (averagedStepEuler F m h x₀ (q * m))] at htri_k
  linarith

/-- **Infinite-horizon $O(h)$ periodic averaging under contraction**: when
$\Phi_h(x) = x + h \bar{F}(x)$ maps $\mathrm{Metric.closedBall}\,x_c\,R$ into itself and is
$(1 - \alpha h)$-contractive there with $m \alpha h \le 1$, for all $k \in \mathbb{N}$ we have
$\|x_k - \bar{x}_k\| \le \exp(1 - \alpha k h) \|x_0 - \bar{x}_0\| + C_\infty h$ and
$x_k \in \mathrm{Metric.closedBall}\,x_c\,R$, where $C_\infty = (2 L M / \alpha + 2 M) m$. -/
theorem norm_periodicStepEuler_sub_averaged_le_exp
    {F : ℕ → E → E} {m : ℕ} {R M L α h : ℝ} {x_c x₀ xbar₀ : E}
    (hm : 1 ≤ m) (hper : ∀ j x, F (j + m) x = F j x)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hα : 0 < α) (hh : 0 ≤ h) (hmαh : (m : ℝ) * α * h ≤ 1)
    (hbound : ∀ j, ∀ x ∈ Metric.closedBall x_c R, ‖F j x‖ ≤ M)
    (hlip : ∀ j, ∀ x ∈ Metric.closedBall x_c R, ∀ y ∈ Metric.closedBall x_c R,
      ‖F j x - F j y‖ ≤ L * ‖x - y‖)
    (hinv : ∀ x ∈ Metric.closedBall x_c R, x + h • averagedDrift F m x ∈ Metric.closedBall x_c R)
    (hcontr : ∀ x ∈ Metric.closedBall x_c R, ∀ y ∈ Metric.closedBall x_c R,
      ‖(x + h • averagedDrift F m x) - (y + h • averagedDrift F m y)‖ ≤ (1 - α * h) * ‖x - y‖)
    (hxbar₀ : xbar₀ ∈ Metric.closedBall x_c R)
    (hroom : ∀ k, ‖averagedStepEuler F m h xbar₀ k - x_c‖ +
      Real.exp 1 * ‖x₀ - xbar₀‖ + (2 * L * M / α + 2 * M) * (m : ℝ) * h +
      (m : ℝ) * h * M ≤ R) (k : ℕ) :
    ‖periodicStepEuler F h x₀ k - averagedStepEuler F m h xbar₀ k‖ ≤
        Real.exp (1 - α * (k : ℝ) * h) * ‖x₀ - xbar₀‖ +
          (2 * L * M / α + 2 * M) * (m : ℝ) * h ∧
      periodicStepEuler F h x₀ k ∈ Metric.closedBall x_c R := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hαh₁ : α * h ≤ 1 := by nlinarith [mul_nonneg hα.le hh]
  have h1αh : 0 ≤ 1 - α * h := by linarith
  have hxbar_mem : ∀ j, averagedStepEuler F m h xbar₀ j ∈ Metric.closedBall x_c R := fun j ↦ by
    have hiter := averagedStepEuler_add_eq_iterate F m h xbar₀ 0 j
    simp only [Nat.zero_add, averagedStepEuler_zero] at hiter
    rw [hiter]
    exact (norm_iterate_sub_le_of_contractive h1αh hinv hcontr j).1 xbar₀ hxbar₀
  have hblocks : ∀ q, ‖periodicStepEuler F h x₀ (q * m) - averagedStepEuler F m h xbar₀ (q * m)‖ ≤
      1 * Real.exp (-((q : ℝ) * (m : ℝ) * α * h)) * ‖x₀ - xbar₀‖ +
        (2 * L * M * (m : ℝ) / α) * h := by
    rcases hh.eq_or_lt with rfl | hh_pos
    · intro q
      have hx_eq : ∀ j, periodicStepEuler F 0 x₀ j = x₀ := fun j ↦ by
        induction j with | zero => rfl | succ j ih => simp [ih]
      have hxbar_eq : ∀ j, averagedStepEuler F m 0 xbar₀ j = xbar₀ := fun j ↦ by
        induction j with | zero => rfl | succ j ih => simp [ih]
      simp [hx_eq, hxbar_eq]
    · set β : ℝ := (1 - α * h) ^ m
      have hβ_nn : 0 ≤ β := pow_nonneg h1αh m
      have hβ_exp : β ≤ Real.exp (-((m : ℝ) * α * h)) :=
        one_sub_pow_le_exp_neg_mul m hαh₁
      have h1β : (m : ℝ) * α * h / 2 ≤ 1 - β :=
        one_sub_one_sub_pow_ge hm hα.le hh_pos.le hmαh
      have hβ_lt : β < 1 := by
        have : 0 < (m : ℝ) * α * h / 2 := div_pos (mul_pos (mul_pos hm_pos hα) hh_pos) zero_lt_two
        linarith
      let e : ℕ → ℝ := fun j ↦
        ‖periodicStepEuler F h x₀ (j * m) - averagedStepEuler F m h xbar₀ (j * m)‖
      refine block_induction_of_step
        (B := Real.exp 1 * ‖x₀ - xbar₀‖ + (2 * L * M / α + 2 * M) * (m : ℝ) * h) ?_ ?_ ?_
      · intro q
        have hexp_le : 1 * Real.exp (-((q : ℝ) * (m : ℝ) * α * h)) ≤ Real.exp 1 := by
          rw [one_mul]
          exact Real.exp_le_exp.mpr
            (by nlinarith [show (0 : ℝ) ≤ (q : ℝ) * (m : ℝ) * α * h by positivity])
        have h2L : 2 * L * M * (m : ℝ) / α * h ≤ (2 * L * M / α + 2 * M) * (m : ℝ) * h := by
          have : 0 ≤ 2 * M * (m : ℝ) * h := by positivity
          linarith [show (2 * L * M / α + 2 * M) * (m : ℝ) * h =
            2 * L * M * (m : ℝ) / α * h + 2 * M * (m : ℝ) * h by ring]
        linarith [mul_le_mul_of_nonneg_right hexp_le (norm_nonneg (x₀ - xbar₀))]
      · simp only [periodicStepEuler_zero, averagedStepEuler_zero, Nat.cast_zero,
          zero_mul, neg_zero, Real.exp_zero, mul_one, one_mul, le_add_iff_nonneg_right]
        positivity
      · intro j hj
        have hstep : ∀ i < j + 1, e (i + 1) ≤ β * e i + L * M * (m : ℝ) ^ 2 * h ^ 2 := by
          intro i hi
          have hi_e := hj i (by omega)
          have hx_tri : ‖periodicStepEuler F h x₀ (i * m) - x_c‖ ≤
              e i + ‖averagedStepEuler F m h xbar₀ (i * m) - x_c‖ := by
            simpa [e] using norm_add_le
              (periodicStepEuler F h x₀ (i * m) - averagedStepEuler F m h xbar₀ (i * m))
              (averagedStepEuler F m h xbar₀ (i * m) - x_c)
          have hblk := norm_periodicStepEuler_block_sub_averaged_le_of_contractive
            (k₀ := i * m) hm hper hh_pos.le hM hL h1αh hbound hlip hinv hcontr
            (by linarith [hroom (i * m)]) (hxbar_mem (i * m))
          have hmul_eq : i * m + m = (i + 1) * m := by ring
          simpa only [e, β, hmul_eq] using hblk
        have hrec := le_of_general_switched_perturbation (f := fun _ ↦ β)
          (fun _ ↦ hβ_nn) hstep
        simp only [Finset.prod_const, Nat.card_Ico, Nat.sub_zero] at hrec
        have hsum_le : ∑ i ∈ Finset.range (j + 1),
            β ^ (j + 1 - (i + 1)) * (L * M * (m : ℝ) ^ 2 * h ^ 2) ≤
            2 * L * M * (m : ℝ) / α * h := by
          have hrew : ∑ i ∈ Finset.range (j + 1),
              β ^ (j + 1 - (i + 1)) * (L * M * (m : ℝ) ^ 2 * h ^ 2) =
              (∑ i ∈ Finset.range (j + 1), β ^ i) * (L * M * (m : ℝ) ^ 2 * h ^ 2) := by
            rw [← Finset.sum_mul, ← Finset.sum_range_reflect (fun i ↦ β ^ i) (j + 1)]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            congr 1
            omega
          rw [hrew]
          calc
            (∑ i ∈ Finset.range (j + 1), β ^ i) * (L * M * (m : ℝ) ^ 2 * h ^ 2)
              ≤ (1 / (1 - β)) * (L * M * (m : ℝ) ^ 2 * h ^ 2) :=
                mul_le_mul_of_nonneg_right (geom_sum_le_inv_one_sub hβ_nn hβ_lt _) (by positivity)
            _ ≤ (1 / ((m : ℝ) * α * h / 2)) * (L * M * (m : ℝ) ^ 2 * h ^ 2) := by
                gcongr
            _ = 2 * L * M * (m : ℝ) / α * h := by field_simp [hm_pos.ne', hα.ne', hh_pos.ne']
        have hpow_exp : β ^ (j + 1) ≤ Real.exp (-(((j + 1 : ℕ) : ℝ) * (m : ℝ) * α * h)) := by
          calc
            β ^ (j + 1) ≤ (Real.exp (-((m : ℝ) * α * h))) ^ (j + 1) :=
                pow_le_pow_left₀ hβ_nn hβ_exp (j + 1)
            _ = Real.exp (-(((j + 1 : ℕ) : ℝ) * (m : ℝ) * α * h)) := by
                rw [← Real.exp_nat_mul]; congr 1; ring
        have he0' : e 0 = ‖x₀ - xbar₀‖ := by simp [e]
        rw [he0'] at hrec
        rw [one_mul]
        exact hrec.trans (add_le_add
          (mul_le_mul_of_nonneg_right hpow_exp (norm_nonneg _)) hsum_le)
  have hres := block_decay_to_all_steps hm hM hα hh le_rfl zero_le_one (by positivity)
    (fun k₀ r hr ↦ norm_periodicStepEuler_sub_block_start_le hh hM hbound hr)
    (fun k₀ r hr ↦ norm_averagedStepEuler_sub_block_start_le hm hh hM
      (fun j _ x hx ↦ hbound j x hx) hr)
    (fun j ↦ by
      have hexp1 : 1 * Real.exp ((m : ℝ) * α * h) ≤ Real.exp 1 := by
        rw [one_mul]; exact Real.exp_le_exp.mpr hmαh
      have hmul := mul_le_mul_of_nonneg_right hexp1 (norm_nonneg (x₀ - xbar₀))
      linarith [hroom j, show (2 * L * M * (m : ℝ) / α + 2 * M * (m : ℝ)) * h =
        (2 * L * M / α + 2 * M) * (m : ℝ) * h by ring])
    hblocks k
  refine ⟨?_, hres.2⟩
  have hexp_k : Real.exp ((m : ℝ) * α * h - α * (k : ℝ) * h) ≤
      Real.exp (1 - α * (k : ℝ) * h) :=
    Real.exp_le_exp.mpr (by linarith [hmαh])
  have hmul_k := mul_le_mul_of_nonneg_right hexp_k (norm_nonneg (x₀ - xbar₀))
  have h1 := hres.1
  rw [one_mul] at h1
  linarith [show (2 * L * M * (m : ℝ) / α + 2 * M * (m : ℝ)) * h =
    (2 * L * M / α + 2 * M) * (m : ℝ) * h by ring]

end UnswitchedAveraging

end PaperLib.Dynamics
