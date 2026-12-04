module

public import PaperLib.Dynamics.Flow.DiscreteAveraging.Basic
public import PaperLib.Dynamics.Flow.DiscreteAveraging.Perturbation

/-!
# Perturbation Error Bounds for Switched Periodic Discrete-Time Averaging

This module develops explicit quantitative perturbation estimates comparing mode-switched
time-periodic forward-Euler discrete-time trajectories against their switched period-averaged
counterparts on a real normed vector space $E$:

1. **Switched periodic discrete-time averaging**:
   Recursive switched step maps `PaperLib.Dynamics.switchedPeriodicStepEuler` and
   `PaperLib.Dynamics.switchedAveragedStepEuler`, global tracking under period-aligned switching
   with active-mode outage ratio bound
   `PaperLib.Dynamics.norm_switchedPeriodicStepEuler_sub_averaged_le_of_aligned`, and global
   tracking under bounded physical-time switching frequency
   `PaperLib.Dynamics.norm_switchedPeriodicStepEuler_sub_averaged_le_of_dwell`.
2. **Period-nonaligned switching counterexample**:
   The explicit period-$2$ switching counterexample `PaperLib.Dynamics.nonalignedObstructionF0`,
   `PaperLib.Dynamics.nonalignedObstructionF1`, `PaperLib.Dynamics.nonalignedObstructionRho`, exact
   closed-form formulas `PaperLib.Dynamics.nonalignedObstruction_eq`, asymptotic separation
   `PaperLib.Dynamics.nonalignedObstruction_tendsto_atTop`, and finite-horizon $O(1)$ discrepancy
   limit `PaperLib.Dynamics.nonalignedObstruction_tendsto_nhdsWithin`.

## Main declarations

- `PaperLib.Dynamics.switchedPeriodicStepEuler`,
  `PaperLib.Dynamics.switchedAveragedStepEuler`,
  `PaperLib.Dynamics.norm_switchedPeriodicStepEuler_sub_averaged_le_of_aligned`,
  `PaperLib.Dynamics.norm_switchedPeriodicStepEuler_sub_averaged_le_of_dwell`.
- `PaperLib.Dynamics.nonalignedObstructionF0`, `PaperLib.Dynamics.nonalignedObstructionF1`,
  `PaperLib.Dynamics.nonalignedObstructionRho`, `PaperLib.Dynamics.nonalignedObstruction_eq`,
  `PaperLib.Dynamics.nonalignedObstruction_tendsto_atTop`,
  `PaperLib.Dynamics.nonalignedObstruction_tendsto_nhdsWithin`.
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
  induction n with
  | zero => simp
  | succ n ih =>
    have hc_lt : ∀ k < n, 0 ≤ c k := fun k hk ↦ hc k (Nat.lt_succ_of_lt hk)
    have hd_lt : ∀ k < n, 0 ≤ d k := fun k hk ↦ hd k (Nat.lt_succ_of_lt hk)
    have h_ih := ih hc_lt hd_lt (fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk))
    have hcn : 0 ≤ c n := hc n (Nat.lt_succ_self n)
    have hdn : 0 ≤ d n := hd n (Nat.lt_succ_self n)
    have hsc : 0 ≤ ∑ k ∈ Finset.range n, c k :=
      Finset.sum_nonneg fun k hk ↦ hc_lt k (Finset.mem_range.mp hk)
    have hsd : 0 ≤ ∑ k ∈ Finset.range n, d k :=
      Finset.sum_nonneg fun k hk ↦ hd_lt k (Finset.mem_range.mp hk)
    have h1cn : 1 + c n ≤ Real.exp (c n) := by linarith [Real.add_one_le_exp (c n)]
    have hexp_ge : 1 ≤ Real.exp (∑ k ∈ Finset.range n, c k + c n) :=
      Real.one_le_exp (add_nonneg hsc hcn)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Real.exp_add]
    calc
      e (n + 1) ≤ (1 + c n) * e n + d n := hstep n (Nat.lt_succ_self n)
      _ ≤ (1 + c n) * (Real.exp (∑ k ∈ Finset.range n, c k) *
            (e 0 + ∑ k ∈ Finset.range n, d k)) + d n :=
          add_le_add (mul_le_mul_of_nonneg_left h_ih (by linarith)) le_rfl
      _ ≤ Real.exp (c n) * (Real.exp (∑ k ∈ Finset.range n, c k) *
            (e 0 + ∑ k ∈ Finset.range n, d k)) +
            Real.exp (∑ k ∈ Finset.range n, c k) * Real.exp (c n) * d n :=
          add_le_add
            (mul_le_mul_of_nonneg_right h1cn
              (mul_nonneg (Real.exp_pos _).le (add_nonneg he₀ hsd)))
            (by rw [← Real.exp_add]; exact le_mul_of_one_le_left hdn hexp_ge)
      _ = Real.exp (∑ k ∈ Finset.range n, c k) * Real.exp (c n) *
            (e 0 + (∑ k ∈ Finset.range n, d k + d n)) := by ring

private lemma le_of_contractive_perturbation_const_forcing_le {e d : ℕ → ℝ} {σ : ℕ → Bool}
    {q η ν D : ℝ} {n : ℕ} (hq₀ : 0 < q) (hq₁ : q < 1) (he₀ : 0 ≤ e 0) (hD : 0 ≤ D)
    (hd : ∀ k < n, 0 ≤ d k) (hd_le : ∀ k < n, d k ≤ D)
    (hstep : ∀ k < n, e (k + 1) ≤ (if σ k then q else 1) * e k + d k)
    (hσ : HasOutageRatioBound σ η ν) (hν : ν < 1) :
    e n ≤ q ^ (-η) * (Real.exp (Real.log q * (1 - ν) * n) * e 0 +
      D / (1 - Real.exp (Real.log q * (1 - ν)))) := by
  let e' : ℕ → ℝ := fun k ↦ if k ≤ n then max (e k) 0 else 0
  let d' : ℕ → ℝ := fun k ↦ if k < n then d k else 0
  have he'0 : e' 0 = e 0 := by simp [e', max_eq_left he₀]
  have hstep' : ∀ k, e' (k + 1) ≤ (if σ k then q else 1) * e' k + d' k := fun k ↦ by
    dsimp [e', d']
    by_cases hk : k < n
    · have hk1 : k + 1 ≤ n := hk
      simp only [hk, hk1, hk.le, ↓reduceIte]
      have hfac : 0 ≤ (if σ k then q else 1) := by cases σ k <;> simp [hq₀.le]
      have hdk : 0 ≤ d k := hd k hk
      refine max_le ?_ (by positivity)
      linarith [hstep k hk, mul_le_mul_of_nonneg_left (le_max_left (e k) 0) hfac]
    · have hk1 : ¬ k + 1 ≤ n := by omega
      simp only [hk, hk1, ↓reduceIte, add_zero]
      split_ifs <;> positivity
  have hbound := le_of_contractive_perturbation_const_forcing hq₀ hq₁ (by rw [he'0]; exact he₀) hD
    (fun k ↦ if hk : k < n then by simpa [d', hk] using hd k hk else by simp [d', hk])
    (fun k ↦ if hk : k < n then by simpa [d', hk] using hd_le k hk else by simp [d', hk, hD])
    hstep' hσ hν n
  rw [he'0] at hbound
  have hen : e n ≤ e' n := by simp [e']
  exact hen.trans hbound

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

section SwitchedAveraging

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Switched periodic forward-Euler trajectory $x_{k+1} = x_k + h F(\rho(k), k, x_k)$ driven by a
mode signal $\rho : \mathbb{N} \to \iota$. -/
@[expose] def switchedPeriodicStepEuler {ι : Type*} (F : ι → ℕ → E → E) (ρ : ℕ → ι) (h : ℝ)
    (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 =>
      let x := switchedPeriodicStepEuler F ρ h x₀ k
      x + h • F (ρ k) k x

/-- Definitional equation for `PaperLib.Dynamics.switchedPeriodicStepEuler`. -/
lemma switchedPeriodicStepEuler_def {ι : Type*} (F : ι → ℕ → E → E) (ρ : ℕ → ι) (h : ℝ)
    (x₀ : E) :
    switchedPeriodicStepEuler F ρ h x₀ = fun k ↦ match k with
      | 0 => x₀
      | k + 1 =>
          let x := switchedPeriodicStepEuler F ρ h x₀ k
          x + h • F (ρ k) k x := by
  funext k; cases k <;> rfl

/-- Initial value of `PaperLib.Dynamics.switchedPeriodicStepEuler` at $k = 0$. -/
@[simp, grind =]
lemma switchedPeriodicStepEuler_zero {ι : Type*} (F : ι → ℕ → E → E) (ρ : ℕ → ι) (h : ℝ)
    (x₀ : E) :
    switchedPeriodicStepEuler F ρ h x₀ 0 = x₀ := rfl

/-- One-step recursion for `PaperLib.Dynamics.switchedPeriodicStepEuler` at $k + 1$. -/
@[simp, grind =]
lemma switchedPeriodicStepEuler_succ {ι : Type*} (F : ι → ℕ → E → E) (ρ : ℕ → ι) (h : ℝ)
    (x₀ : E) (k : ℕ) :
    switchedPeriodicStepEuler F ρ h x₀ (k + 1) =
      switchedPeriodicStepEuler F ρ h x₀ k + h • F (ρ k) k (switchedPeriodicStepEuler F ρ h x₀ k) :=
  rfl

/-- Switched period-$m$ averaged forward-Euler trajectory
$\bar{x}_{k+1} = \bar{x}_k + h \overline{F(\rho(k))}(\bar{x}_k)$. -/
@[expose] noncomputable def switchedAveragedStepEuler {ι : Type*} (F : ι → ℕ → E → E) (ρ : ℕ → ι)
    (m : ℕ) (h : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 =>
      let x := switchedAveragedStepEuler F ρ m h x₀ k
      x + h • averagedDrift (F (ρ k)) m x

/-- Definitional equation for `PaperLib.Dynamics.switchedAveragedStepEuler`. -/
lemma switchedAveragedStepEuler_def {ι : Type*} (F : ι → ℕ → E → E) (ρ : ℕ → ι) (m : ℕ)
    (h : ℝ) (x₀ : E) :
    switchedAveragedStepEuler F ρ m h x₀ = fun k ↦ match k with
      | 0 => x₀
      | k + 1 =>
          let x := switchedAveragedStepEuler F ρ m h x₀ k
          x + h • averagedDrift (F (ρ k)) m x := by
  funext k; cases k <;> rfl

/-- Initial value of `PaperLib.Dynamics.switchedAveragedStepEuler` at $k = 0$. -/
@[simp, grind =]
lemma switchedAveragedStepEuler_zero {ι : Type*} (F : ι → ℕ → E → E) (ρ : ℕ → ι) (m : ℕ)
    (h : ℝ) (x₀ : E) :
    switchedAveragedStepEuler F ρ m h x₀ 0 = x₀ := rfl

/-- One-step recursion for `PaperLib.Dynamics.switchedAveragedStepEuler` at $k + 1$. -/
@[simp, grind =]
lemma switchedAveragedStepEuler_succ {ι : Type*} (F : ι → ℕ → E → E) (ρ : ℕ → ι) (m : ℕ)
    (h : ℝ) (x₀ : E) (k : ℕ) :
    switchedAveragedStepEuler F ρ m h x₀ (k + 1) =
      switchedAveragedStepEuler F ρ m h x₀ k +
        h • averagedDrift (F (ρ k)) m (switchedAveragedStepEuler F ρ m h x₀ k) :=
  rfl

private lemma switchedPeriodicStepEuler_eq_periodic_of_const {ι : Type*} (F : ι → ℕ → E → E)
    (ρ : ℕ → ι) (h : ℝ) (x₀ : E) (k₀ r : ℕ) (hconst : ∀ j < r, ρ (k₀ + j) = ρ k₀) :
    switchedPeriodicStepEuler F ρ h x₀ (k₀ + r) =
      periodicStepEuler (fun j x ↦ F (ρ k₀) (k₀ + j) x) h
        (switchedPeriodicStepEuler F ρ h x₀ k₀) r := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [← Nat.add_assoc, switchedPeriodicStepEuler_succ, periodicStepEuler_succ,
        ih (fun j hj ↦ hconst j (Nat.lt_succ_of_lt hj)), hconst r (Nat.lt_succ_self r)]

private lemma switchedAveragedStepEuler_eq_averaged_of_const {ι : Type*} (F : ι → ℕ → E → E)
    (ρ : ℕ → ι) (m : ℕ) (h : ℝ) (x₀ : E) (k₀ r : ℕ) (hconst : ∀ j < r, ρ (k₀ + j) = ρ k₀) :
    switchedAveragedStepEuler F ρ m h x₀ (k₀ + r) =
      averagedStepEuler (F (ρ k₀)) m h (switchedAveragedStepEuler F ρ m h x₀ k₀) r := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [← Nat.add_assoc, switchedAveragedStepEuler_succ, averagedStepEuler_succ,
        ih (fun j hj ↦ hconst j (Nat.lt_succ_of_lt hj)), hconst r (Nat.lt_succ_self r)]

private lemma norm_switched_aligned_block_le {ι : Type*}
    {F : ι → ℕ → E → E} {ρ : ℕ → ι} {m q : ℕ} {h R M L α : ℝ} {x_c x₀ xbar₀ : E}
    {P_act : Set ι} [DecidablePred (· ∈ P_act)]
    (hm : 1 ≤ m) (hper : ∀ p j x, F p (j + m) x = F p j x)
    (hh₀ : 0 < h) (hM : 0 ≤ M) (hL : 0 ≤ L) (hmαh : (m : ℝ) * α * h ≤ 1)
    (hbound : ∀ p j, ∀ x ∈ Metric.closedBall x_c R, ‖F p j x‖ ≤ M)
    (hlip : ∀ p j, ∀ x ∈ Metric.closedBall x_c R, ∀ y ∈ Metric.closedBall x_c R,
      ‖F p j x - F p j y‖ ≤ L * ‖x - y‖)
    (hinv : ∀ p, ∀ x ∈ Metric.closedBall x_c R,
      x + h • averagedDrift (F p) m x ∈ Metric.closedBall x_c R)
    (hcontr_act : ∀ p ∈ P_act, ∀ x ∈ Metric.closedBall x_c R, ∀ y ∈ Metric.closedBall x_c R,
      ‖(x + h • averagedDrift (F p) m x) - (y + h • averagedDrift (F p) m y)‖ ≤
        (1 - α * h) * ‖x - y‖)
    (hnonexp_out : ∀ p ∉ P_act, ∀ x ∈ Metric.closedBall x_c R, ∀ y ∈ Metric.closedBall x_c R,
      ‖(x + h • averagedDrift (F p) m x) - (y + h • averagedDrift (F p) m y)‖ ≤ ‖x - y‖)
    (halign_q : ∀ r < m, ρ (q * m + r) = ρ (q * m))
    (hx_rad : ‖switchedPeriodicStepEuler F ρ h x₀ (q * m) - x_c‖ + (m : ℝ) * h * M ≤ R)
    (hxbar_mem : switchedAveragedStepEuler F ρ m h xbar₀ (q * m) ∈ Metric.closedBall x_c R) :
    ‖switchedPeriodicStepEuler F ρ h x₀ ((q + 1) * m) -
        switchedAveragedStepEuler F ρ m h xbar₀ ((q + 1) * m)‖ ≤
      (if decide (ρ (q * m) ∈ P_act) then (1 - α * h) ^ m else 1) *
        ‖switchedPeriodicStepEuler F ρ h x₀ (q * m) -
          switchedAveragedStepEuler F ρ m h xbar₀ (q * m)‖ +
        L * M * (m : ℝ) ^ 2 * h ^ 2 := by
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have h1αh : 0 ≤ 1 - α * h := by nlinarith [mul_pos (by linarith : (0 : ℝ) < (m : ℝ)) hh₀]
  let p := ρ (q * m)
  let q_step : ℝ := if decide (p ∈ P_act) then 1 - α * h else 1
  have hq_nn : 0 ≤ q_step := by dsimp [q_step]; split_ifs <;> linarith
  have hq_pow : q_step ^ m = if decide (ρ (q * m) ∈ P_act) then (1 - α * h) ^ m else 1 := by
    dsimp [q_step, p]; split_ifs <;> simp
  rw [show (q + 1) * m = q * m + m by ring,
    switchedPeriodicStepEuler_eq_periodic_of_const F ρ h x₀ (q * m) m halign_q,
    switchedAveragedStepEuler_eq_averaged_of_const F ρ m h xbar₀ (q * m) m halign_q]
  have havg_shift : averagedDrift (fun r x ↦ F p (q * m + r) x) m = averagedDrift (F p) m := by
    funext x; rw [averagedDrift_def, averagedDrift_def]; congr 1
    have hico := sum_Ico_eq_sum_range_of_periodic (g := fun j ↦ F p j x) hm
      (fun j ↦ hper p j x) (q * m)
    rw [Finset.sum_Ico_eq_sum_range] at hico; simpa using hico
  have hinv_shift : ∀ x ∈ Metric.closedBall x_c R,
      x + h • averagedDrift (fun r x ↦ F p (q * m + r) x) m x ∈ Metric.closedBall x_c R := by
    intro x hx; rw [havg_shift]; exact hinv p x hx
  have hcontr_shift : ∀ x ∈ Metric.closedBall x_c R, ∀ y ∈ Metric.closedBall x_c R,
      ‖(x + h • averagedDrift (fun r x ↦ F p (q * m + r) x) m x) -
        (y + h • averagedDrift (fun r x ↦ F p (q * m + r) x) m y)‖ ≤ q_step * ‖x - y‖ := by
    intro x hx y hy; rw [havg_shift]; dsimp [q_step]
    by_cases hp : p ∈ P_act
    · simp only [hp, decide_true, ↓reduceIte]; exact hcontr_act p hp x hx y hy
    · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte, one_mul]
      exact hnonexp_out p hp x hx y hy
  have hblk := norm_periodicStepEuler_block_sub_averaged_le_of_contractive
    (F := fun r x ↦ F p (q * m + r) x) (k₀ := 0)
    (x₀ := switchedPeriodicStepEuler F ρ h x₀ (q * m))
    (xbar₀ := switchedAveragedStepEuler F ρ m h xbar₀ (q * m))
    hm (fun j x ↦ by simpa [Nat.add_assoc, Nat.add_right_comm] using hper p (q * m + j) x)
    hh₀.le hM hL hq_nn
    (fun j x hx ↦ hbound p (q * m + j) x hx) (fun j x hx y hy ↦ hlip p (q * m + j) x hx y hy)
    hinv_shift hcontr_shift (by simpa using hx_rad) (by simpa using hxbar_mem)
  have havg_eq : averagedStepEuler (fun r x ↦ F p (q * m + r) x) m h
      (switchedAveragedStepEuler F ρ m h xbar₀ (q * m)) m =
      averagedStepEuler (F p) m h (switchedAveragedStepEuler F ρ m h xbar₀ (q * m)) m := by
    have h1 := averagedStepEuler_add_eq_iterate (fun r x ↦ F p (q * m + r) x) m h
      (switchedAveragedStepEuler F ρ m h xbar₀ (q * m)) 0 m
    have h2 := averagedStepEuler_add_eq_iterate (F p) m h
      (switchedAveragedStepEuler F ρ m h xbar₀ (q * m)) 0 m
    simp only [Nat.zero_add, averagedStepEuler_zero] at h1 h2
    rw [h1, h2, havg_shift]
  simp only [Nat.zero_add, periodicStepEuler_zero, averagedStepEuler_zero] at hblk
  rw [havg_eq, hq_pow] at hblk
  exact hblk

/-- **Switched periodic discrete-time averaging under period-aligned switching**: when
$\rho(q m + r) = \rho(q m)$ for all $q \in \mathbb{N}$ and $r < m$, and the block-level active
indicator $\sigma_{\mathrm{blk}}(q) = \mathrm{decide}(\rho(q m) \in P_{\mathrm{act}})$ satisfies
`PaperLib.Dynamics.HasOutageRatioBound _ η ν` with $\nu < 1$, for all $k \in \mathbb{N}$ we have
$\|x_k - \bar{x}_k\| \le \exp(\eta + m \alpha h_0 - \alpha (1 - \nu) k h) \|x_0 - \bar{x}_0\| +
C_{\mathrm{sw}, 1} h$ and $x_k \in \mathrm{Metric.closedBall}\,x_c\,R$, where
$C_{\mathrm{sw}, 1} = (2 \exp(\eta) L M / (\alpha (1 - \nu)) + 2 M) m$. -/
theorem norm_switchedPeriodicStepEuler_sub_averaged_le_of_aligned {ι : Type*}
    {F : ι → ℕ → E → E} {ρ : ℕ → ι} {m : ℕ} {R M L α h h₀ η ν : ℝ} {x_c x₀ xbar₀ : E}
    {P_act : Set ι} [DecidablePred (· ∈ P_act)]
    (hm : 1 ≤ m) (hper : ∀ p j x, F p (j + m) x = F p j x)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hα : 0 < α)
    (hh₀ : 0 < h) (hh_le : h ≤ h₀) (hmαh₀ : (m : ℝ) * α * h₀ ≤ 1 / 2)
    (hbound : ∀ p j, ∀ x ∈ Metric.closedBall x_c R, ‖F p j x‖ ≤ M)
    (hlip : ∀ p j, ∀ x ∈ Metric.closedBall x_c R, ∀ y ∈ Metric.closedBall x_c R,
      ‖F p j x - F p j y‖ ≤ L * ‖x - y‖)
    (hinv : ∀ p, ∀ x ∈ Metric.closedBall x_c R,
      x + h • averagedDrift (F p) m x ∈ Metric.closedBall x_c R)
    (hcontr_act : ∀ p ∈ P_act, ∀ x ∈ Metric.closedBall x_c R, ∀ y ∈ Metric.closedBall x_c R,
      ‖(x + h • averagedDrift (F p) m x) - (y + h • averagedDrift (F p) m y)‖ ≤
        (1 - α * h) * ‖x - y‖)
    (hnonexp_out : ∀ p ∉ P_act, ∀ x ∈ Metric.closedBall x_c R, ∀ y ∈ Metric.closedBall x_c R,
      ‖(x + h • averagedDrift (F p) m x) - (y + h • averagedDrift (F p) m y)‖ ≤ ‖x - y‖)
    (halign : ∀ q r, r < m → ρ (q * m + r) = ρ (q * m))
    (hσ : HasOutageRatioBound (fun q ↦ decide (ρ (q * m) ∈ P_act)) η ν) (hν : ν < 1)
    (hxbar₀ : xbar₀ ∈ Metric.closedBall x_c R)
    (hroom : ∀ k, ‖switchedAveragedStepEuler F ρ m h xbar₀ k - x_c‖ +
      Real.exp (η + (m : ℝ) * α * h₀) * ‖x₀ - xbar₀‖ +
      (2 * Real.exp η * L * M / (α * (1 - ν)) + 2 * M) * (m : ℝ) * h +
      (m : ℝ) * h * M ≤ R) (k : ℕ) :
    ‖switchedPeriodicStepEuler F ρ h x₀ k - switchedAveragedStepEuler F ρ m h xbar₀ k‖ ≤
        Real.exp (η + (m : ℝ) * α * h₀ - α * (1 - ν) * (k : ℝ) * h) * ‖x₀ - xbar₀‖ +
          (2 * Real.exp η * L * M / (α * (1 - ν)) + 2 * M) * (m : ℝ) * h ∧
      switchedPeriodicStepEuler F ρ h x₀ k ∈ Metric.closedBall x_c R := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hmαh_half : (m : ℝ) * α * h ≤ 1 / 2 := by nlinarith [mul_pos hm_pos hα]
  have hmαh_one : (m : ℝ) * α * h ≤ 1 := by linarith
  have hαh_half : α * h ≤ 1 / 2 := by nlinarith [mul_pos hα hh₀]
  have h1αh_pos : 0 < 1 - α * h := by linarith
  have h1ν_pos : 0 < 1 - ν := sub_pos.mpr hν
  have h1ν_le : 1 - ν ≤ 1 := by linarith [hσ.2.1]
  have hxbar_mem : ∀ j, switchedAveragedStepEuler F ρ m h xbar₀ j ∈ Metric.closedBall x_c R :=
    fun j ↦ by induction j with
      | zero => exact hxbar₀
      | succ j ih => rw [switchedAveragedStepEuler_succ]; exact hinv _ _ ih
  let σ : ℕ → Bool := fun q ↦ decide (ρ (q * m) ∈ P_act)
  set β : ℝ := (1 - α * h) ^ m
  have hβ_pos : 0 < β := pow_pos h1αh_pos m
  have hβ_exp : β ≤ Real.exp (-((m : ℝ) * α * h)) :=
    one_sub_pow_le_exp_neg_mul m (by linarith)
  have hβ_lt : β < 1 := by
    have : 0 < (m : ℝ) * α * h / 2 := by positivity
    linarith [one_sub_one_sub_pow_ge hm hα.le hh₀.le hmαh_one]
  have hβ_low : Real.exp (-1) ≤ β := by
    set u := α * h
    have hexp_u : 1 / (1 - u) ≤ Real.exp (2 * u) := by
      have h1 : u / (1 - u) + 1 ≤ Real.exp (u / (1 - u)) := Real.add_one_le_exp _
      rw [show u / (1 - u) + 1 = 1 / (1 - u) by field_simp [h1αh_pos.ne']; ring] at h1
      exact h1.trans (Real.exp_le_exp.mpr
        (by rw [div_le_iff₀ h1αh_pos]; nlinarith [mul_nonneg hα.le hh₀.le]))
    have h1u_ge : Real.exp (-2 * u) ≤ 1 - u := by
      calc
        Real.exp (-2 * u) = Real.exp (-2 * u) * (1 / (1 - u) * (1 - u)) := by
            rw [one_div_mul_cancel h1αh_pos.ne', mul_one]
        _ ≤ Real.exp (-2 * u) * (Real.exp (2 * u) * (1 - u)) := by
            gcongr
        _ = (Real.exp (-2 * u) * Real.exp (2 * u)) * (1 - u) := by ring
        _ = 1 - u := by
            rw [← Real.exp_add, show -2 * u + 2 * u = 0 by ring, Real.exp_zero, one_mul]
    calc
      Real.exp (-1) ≤ Real.exp (-((m : ℝ) * (2 * u))) :=
        Real.exp_le_exp.mpr (by linarith [show (m : ℝ) * (2 * u) = 2 * ((m : ℝ) * α * h) by ring])
      _ = (Real.exp (-2 * u)) ^ m := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (1 - u) ^ m := pow_le_pow_left₀ (Real.exp_pos _).le h1u_ge m
  have hβ_rpow : β ^ (-η) ≤ Real.exp η := by
    rw [Real.rpow_def_of_pos hβ_pos]; apply Real.exp_le_exp.mpr
    have hlog := Real.log_le_log (Real.exp_pos (-1)) hβ_low; rw [Real.log_exp] at hlog
    nlinarith [hσ.1]
  have hlogβ_le : Real.log β ≤ -((m : ℝ) * α * h) := by
    have := Real.log_le_log hβ_pos hβ_exp; rwa [Real.log_exp] at this
  have hden_ge : (m : ℝ) * α * (1 - ν) * h / 2 ≤ 1 - Real.exp (Real.log β * (1 - ν)) := by
    have hexp_le : Real.exp (Real.log β * (1 - ν)) ≤ Real.exp (-((m : ℝ) * α * (1 - ν) * h)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    linarith [one_sub_exp_neg_ge (by positivity : 0 ≤ (m : ℝ) * α * (1 - ν) * h) (by nlinarith)]
  let e : ℕ → ℝ := fun j ↦
    ‖switchedPeriodicStepEuler F ρ h x₀ (j * m) - switchedAveragedStepEuler F ρ m h xbar₀ (j * m)‖
  have hblocks : ∀ q, e q ≤
      Real.exp η * Real.exp (-((q : ℝ) * (m : ℝ) * α * (1 - ν) * h)) * ‖x₀ - xbar₀‖ +
        (2 * Real.exp η * L * M * (m : ℝ) / (α * (1 - ν))) * h := by
    refine block_induction_of_step
      (B := Real.exp (η + (m : ℝ) * α * h₀) * ‖x₀ - xbar₀‖ +
        (2 * Real.exp η * L * M / (α * (1 - ν)) + 2 * M) * (m : ℝ) * h) ?_ ?_ ?_
    · intro q
      have hh₀_nn : 0 ≤ h₀ := hh₀.le.trans hh_le
      have hexp_i : Real.exp η * Real.exp (-((q : ℝ) * (m : ℝ) * α * (1 - ν) * h)) ≤
          Real.exp (η + (m : ℝ) * α * h₀) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have : 0 ≤ (q : ℝ) * (m : ℝ) * α * (1 - ν) * h := by positivity
        have : 0 ≤ (m : ℝ) * α * h₀ := by positivity
        linarith
      have h2L : 2 * Real.exp η * L * M * (m : ℝ) / (α * (1 - ν)) * h ≤
          (2 * Real.exp η * L * M / (α * (1 - ν)) + 2 * M) * (m : ℝ) * h := by
        have : 0 ≤ 2 * M * (m : ℝ) * h := by positivity
        linarith [show (2 * Real.exp η * L * M / (α * (1 - ν)) + 2 * M) * (m : ℝ) * h =
          2 * Real.exp η * L * M * (m : ℝ) / (α * (1 - ν)) * h + 2 * M * (m : ℝ) * h by ring]
      linarith [mul_le_mul_of_nonneg_right hexp_i (norm_nonneg (x₀ - xbar₀))]
    · simp only [switchedPeriodicStepEuler_zero, switchedAveragedStepEuler_zero,
        Nat.cast_zero, zero_mul, neg_zero, Real.exp_zero, mul_one, e]
      have hexpη : (1 : ℝ) ≤ Real.exp η := by linarith [Real.add_one_le_exp η, hσ.1]
      have : 0 ≤ 2 * Real.exp η * L * M * (m : ℝ) / (α * (1 - ν)) * h := by positivity
      linarith [le_mul_of_one_le_left (norm_nonneg (x₀ - xbar₀)) hexpη]
    · intro j hj
      have hstep : ∀ i < j + 1,
          e (i + 1) ≤ (if σ i then β else 1) * e i + L * M * (m : ℝ) ^ 2 * h ^ 2 := by
        intro i hi
        have hi_e := hj i (Nat.lt_succ_iff.mp hi)
        have hx_tri : ‖switchedPeriodicStepEuler F ρ h x₀ (i * m) - x_c‖ ≤
            e i + ‖switchedAveragedStepEuler F ρ m h xbar₀ (i * m) - x_c‖ := by
          simpa [e] using norm_add_le
            (switchedPeriodicStepEuler F ρ h x₀ (i * m) -
              switchedAveragedStepEuler F ρ m h xbar₀ (i * m))
            (switchedAveragedStepEuler F ρ m h xbar₀ (i * m) - x_c)
        exact norm_switched_aligned_block_le hm hper hh₀ hM hL hmαh_one
          hbound hlip hinv hcontr_act hnonexp_out (halign i)
          (by linarith [hroom (i * m)]) (hxbar_mem (i * m))
      have hrec := le_of_contractive_perturbation_const_forcing_le hβ_pos hβ_lt
        (by simp [e]) (by positivity) (fun _ _ ↦ by positivity) (fun _ _ ↦ le_rfl)
        hstep hσ hν (n := j + 1)
      have he0 : e 0 = ‖x₀ - xbar₀‖ := by simp [e]
      rw [he0] at hrec
      have hfor_le :
          β ^ (-η) * (L * M * (m : ℝ) ^ 2 * h ^ 2 / (1 - Real.exp (Real.log β * (1 - ν)))) ≤
            2 * Real.exp η * L * M * (m : ℝ) / (α * (1 - ν)) * h := by
        have hden_pos : 0 < (m : ℝ) * α * (1 - ν) * h / 2 :=
          div_pos (mul_pos (mul_pos (mul_pos hm_pos hα) h1ν_pos) hh₀) zero_lt_two
        have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ L * M * (m : ℝ) ^ 2 * h ^ 2)
          hden_pos hden_ge
        calc
          β ^ (-η) * (L * M * (m : ℝ) ^ 2 * h ^ 2 / (1 - Real.exp (Real.log β * (1 - ν))))
            ≤ Real.exp η * (L * M * (m : ℝ) ^ 2 * h ^ 2 / ((m : ℝ) * α * (1 - ν) * h / 2)) :=
              mul_le_mul hβ_rpow hdiv (div_nonneg (by positivity) (hden_pos.le.trans hden_ge))
                (Real.exp_pos _).le
          _ = 2 * Real.exp η * L * M * (m : ℝ) / (α * (1 - ν)) * h := by
              field_simp [hm_pos.ne', hα.ne', h1ν_pos.ne', hh₀.ne']
      have hhom_le :
          β ^ (-η) * (Real.exp (Real.log β * (1 - ν) * ((j + 1 : ℕ) : ℝ)) * ‖x₀ - xbar₀‖) ≤
            Real.exp η * Real.exp (-(((j + 1 : ℕ) : ℝ) * (m : ℝ) * α * (1 - ν) * h)) *
              ‖x₀ - xbar₀‖ := by
        have hexp_prod : Real.exp (Real.log β * (1 - ν) * ((j + 1 : ℕ) : ℝ)) ≤
            Real.exp (-(((j + 1 : ℕ) : ℝ) * (m : ℝ) * α * (1 - ν) * h)) :=
          Real.exp_le_exp.mpr
            (by nlinarith [mul_nonneg h1ν_pos.le (Nat.cast_nonneg (j + 1))])
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hβ_rpow hexp_prod (Real.exp_pos _).le (Real.exp_pos _).le)
          (norm_nonneg (x₀ - xbar₀))
      calc
        e (j + 1) ≤
            β ^ (-η) * (Real.exp (Real.log β * (1 - ν) * ((j + 1 : ℕ) : ℝ)) * ‖x₀ - xbar₀‖) +
            β ^ (-η) * (L * M * (m : ℝ) ^ 2 * h ^ 2 / (1 - Real.exp (Real.log β * (1 - ν)))) := by
          linarith [show β ^ (-η) * (Real.exp (Real.log β * (1 - ν) * ((j + 1 : ℕ) : ℝ)) *
              ‖x₀ - xbar₀‖ +
            L * M * (m : ℝ) ^ 2 * h ^ 2 / (1 - Real.exp (Real.log β * (1 - ν)))) =
            β ^ (-η) * (Real.exp (Real.log β * (1 - ν) * ((j + 1 : ℕ) : ℝ)) * ‖x₀ - xbar₀‖) +
            β ^ (-η) * (L * M * (m : ℝ) ^ 2 * h ^ 2 / (1 - Real.exp (Real.log β * (1 - ν)))) by
              ring]
        _ ≤ Real.exp η * Real.exp (-(((j + 1 : ℕ) : ℝ) * (m : ℝ) * α * (1 - ν) * h)) *
              ‖x₀ - xbar₀‖ +
            2 * Real.exp η * L * M * (m : ℝ) / (α * (1 - ν)) * h := add_le_add hhom_le hfor_le
  have hres := block_decay_to_all_steps (x₀ := x₀) (xbar₀ := xbar₀)
    (A := Real.exp η) (B := 2 * Real.exp η * L * M * (m : ℝ) / (α * (1 - ν)))
    hm hM (mul_pos hα h1ν_pos) hh₀.le hh_le (Real.exp_pos η).le (by positivity)
    (fun (k₀ r : ℕ) hr ↦ norm_euler_rec_sub_block_start_le hh₀.le hM
      (switchedPeriodicStepEuler_succ F ρ h x₀) (fun j z hz ↦ hbound (ρ j) j z hz) hr)
    (fun (k₀ r : ℕ) hr ↦ norm_euler_rec_sub_block_start_le hh₀.le hM
      (switchedAveragedStepEuler_succ F ρ m h xbar₀)
      (fun j z hz ↦ norm_averagedDrift_le hm fun l _ ↦ hbound (ρ j) l z hz) hr)
    (fun j ↦ by
      have hexp_le : Real.exp η * Real.exp ((m : ℝ) * (α * (1 - ν)) * h₀) ≤
          Real.exp (η + (m : ℝ) * α * h₀) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have hh₀_nn : 0 ≤ h₀ := hh₀.le.trans hh_le
        calc
          η + (m : ℝ) * (α * (1 - ν)) * h₀ = η + (m : ℝ) * α * h₀ * (1 - ν) := by ring
          _ ≤ η + (m : ℝ) * α * h₀ * 1 := by gcongr
          _ = η + (m : ℝ) * α * h₀ := by ring
      have hmul := mul_le_mul_of_nonneg_right hexp_le (norm_nonneg (x₀ - xbar₀))
      linarith [hroom j, hmul,
        show (2 * Real.exp η * L * M * (m : ℝ) / (α * (1 - ν)) + 2 * M * (m : ℝ)) * h =
          (2 * Real.exp η * L * M / (α * (1 - ν)) + 2 * M) * (m : ℝ) * h by ring])
    (fun q ↦ (hblocks q).trans_eq (by ring_nf)) k
  have hexp_comb : Real.exp η * Real.exp ((m : ℝ) * (α * (1 - ν)) * h₀ -
      α * (1 - ν) * (k : ℝ) * h) ≤
      Real.exp (η + (m : ℝ) * α * h₀ - α * (1 - ν) * (k : ℝ) * h) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have hh₀_nn : 0 ≤ h₀ := hh₀.le.trans hh_le
    calc
      η + ((m : ℝ) * (α * (1 - ν)) * h₀ - α * (1 - ν) * (k : ℝ) * h)
        = η + (m : ℝ) * α * h₀ * (1 - ν) - α * (1 - ν) * (k : ℝ) * h := by ring
      _ ≤ η + (m : ℝ) * α * h₀ * 1 - α * (1 - ν) * (k : ℝ) * h := by gcongr
      _ = η + (m : ℝ) * α * h₀ - α * (1 - ν) * (k : ℝ) * h := by ring
  have hmul := mul_le_mul_of_nonneg_right hexp_comb (norm_nonneg (x₀ - xbar₀))
  refine ⟨?_, hres.2⟩
  linarith [hres.1,
    show (2 * Real.exp η * L * M * (m : ℝ) / (α * (1 - ν)) + 2 * M * (m : ℝ)) * h =
      (2 * Real.exp η * L * M / (α * (1 - ν)) + 2 * M) * (m : ℝ) * h by ring]

private lemma norm_switched_nonaligned_block_le {ι : Type*}
    {F : ι → ℕ → E → E} {ρ : ℕ → ι} {m q : ℕ} {h R M L : ℝ} {x_c x₀ xbar₀ : E}
    (hm : 1 ≤ m) (hh₀ : 0 < h) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hbound : ∀ p j, ∀ x ∈ Metric.closedBall x_c R, ‖F p j x‖ ≤ M)
    (hlip : ∀ p j, ∀ x ∈ Metric.closedBall x_c R, ∀ y ∈ Metric.closedBall x_c R,
      ‖F p j x - F p j y‖ ≤ L * ‖x - y‖)
    (hx_rad : ‖switchedPeriodicStepEuler F ρ h x₀ (q * m) - x_c‖ + (m : ℝ) * h * M ≤ R)
    (hxbar_rad : ‖switchedAveragedStepEuler F ρ m h xbar₀ (q * m) - x_c‖ + (m : ℝ) * h * M ≤ R) :
    ‖switchedPeriodicStepEuler F ρ h x₀ ((q + 1) * m) -
        switchedAveragedStepEuler F ρ m h xbar₀ ((q + 1) * m)‖ ≤
      Real.exp ((m : ℝ) * L * h) *
        ‖switchedPeriodicStepEuler F ρ h x₀ (q * m) -
          switchedAveragedStepEuler F ρ m h xbar₀ (q * m)‖ +
        2 * Real.exp ((m : ℝ) * L * h) * M * (m : ℝ) * h := by
  let g : ℕ → ℝ := fun r ↦
    ‖switchedPeriodicStepEuler F ρ h x₀ (q * m + r) -
      switchedAveragedStepEuler F ρ m h xbar₀ (q * m + r)‖
  have hstep : ∀ r < m, g (r + 1) ≤ (1 + L * h) * g r + 2 * M * h := by
    intro r hr
    have hr_le : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hr.le
    have hr_sub : (r : ℝ) * h * M ≤ (m : ℝ) * h * M := by gcongr
    have hx_mem := (norm_euler_rec_sub_block_start_le hh₀.le hM
      (switchedPeriodicStepEuler_succ F ρ h x₀) (fun j z hz ↦ hbound (ρ j) j z hz)
      (by linarith)).2
    have hxbar_mem := (norm_euler_rec_sub_block_start_le hh₀.le hM
      (switchedAveragedStepEuler_succ F ρ m h xbar₀)
      (fun j z hz ↦ norm_averagedDrift_le hm fun l _ ↦ hbound (ρ j) l z hz) (by linarith)).2
    have hdiff :
        switchedPeriodicStepEuler F ρ h x₀ (q * m + (r + 1)) -
            switchedAveragedStepEuler F ρ m h xbar₀ (q * m + (r + 1)) =
          (switchedPeriodicStepEuler F ρ h x₀ (q * m + r) -
            switchedAveragedStepEuler F ρ m h xbar₀ (q * m + r)) +
            h • (F (ρ (q * m + r)) (q * m + r) (switchedPeriodicStepEuler F ρ h x₀ (q * m + r)) -
              F (ρ (q * m + r)) (q * m + r)
                (switchedAveragedStepEuler F ρ m h xbar₀ (q * m + r))) +
            h • (F (ρ (q * m + r)) (q * m + r)
                (switchedAveragedStepEuler F ρ m h xbar₀ (q * m + r)) -
              averagedDrift (F (ρ (q * m + r))) m
                (switchedAveragedStepEuler F ρ m h xbar₀ (q * m + r))) := by
      rw [← Nat.add_assoc, switchedPeriodicStepEuler_succ, switchedAveragedStepEuler_succ,
        smul_sub, smul_sub]; abel
    have hlip_step := hlip (ρ (q * m + r)) (q * m + r) _ hx_mem _ hxbar_mem
    have hfb :
        ‖F (ρ (q * m + r)) (q * m + r) (switchedAveragedStepEuler F ρ m h xbar₀ (q * m + r)) -
          averagedDrift (F (ρ (q * m + r))) m
            (switchedAveragedStepEuler F ρ m h xbar₀ (q * m + r))‖ ≤ 2 * M := by
      calc
        ‖F (ρ (q * m + r)) (q * m + r) (switchedAveragedStepEuler F ρ m h xbar₀ (q * m + r)) -
            averagedDrift (F (ρ (q * m + r))) m
              (switchedAveragedStepEuler F ρ m h xbar₀ (q * m + r))‖
          ≤ ‖F (ρ (q * m + r)) (q * m + r)
                (switchedAveragedStepEuler F ρ m h xbar₀ (q * m + r))‖ +
              ‖averagedDrift (F (ρ (q * m + r))) m
                (switchedAveragedStepEuler F ρ m h xbar₀ (q * m + r))‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add (hbound _ _ _ hxbar_mem)
            (norm_averagedDrift_le (F := F (ρ (q * m + r))) hm fun j _ ↦ hbound _ j _ hxbar_mem)
        _ = 2 * M := by ring
    dsimp [g]; rw [hdiff]
    calc
      ‖(switchedPeriodicStepEuler F ρ h x₀ (q * m + r) -
          switchedAveragedStepEuler F ρ m h xbar₀ (q * m + r)) +
        h • (F (ρ (q * m + r)) (q * m + r) (switchedPeriodicStepEuler F ρ h x₀ (q * m + r)) -
          F (ρ (q * m + r)) (q * m + r) (switchedAveragedStepEuler F ρ m h xbar₀ (q * m + r))) +
        h • (F (ρ (q * m + r)) (q * m + r) (switchedAveragedStepEuler F ρ m h xbar₀ (q * m + r)) -
          averagedDrift (F (ρ (q * m + r))) m
            (switchedAveragedStepEuler F ρ m h xbar₀ (q * m + r)))‖
        ≤ ‖switchedPeriodicStepEuler F ρ h x₀ (q * m + r) -
            switchedAveragedStepEuler F ρ m h xbar₀ (q * m + r)‖ +
          ‖h • (F (ρ (q * m + r)) (q * m + r) (switchedPeriodicStepEuler F ρ h x₀ (q * m + r)) -
            F (ρ (q * m + r)) (q * m + r)
              (switchedAveragedStepEuler F ρ m h xbar₀ (q * m + r)))‖ +
          ‖h • (F (ρ (q * m + r)) (q * m + r)
              (switchedAveragedStepEuler F ρ m h xbar₀ (q * m + r)) -
            averagedDrift (F (ρ (q * m + r))) m
              (switchedAveragedStepEuler F ρ m h xbar₀ (q * m + r)))‖ := by
          exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ g r + h * (L * g r) + h * (2 * M) := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hh₀.le]
          linarith [mul_le_mul_of_nonneg_left hlip_step hh₀.le,
            mul_le_mul_of_nonneg_left hfb hh₀.le]
      _ = (1 + L * h) * g r + 2 * M * h := by ring
  have hgron := le_of_discrete_gronwall_le (e := g) (c := fun _ ↦ L * h) (d := fun _ ↦ 2 * M * h)
    (norm_nonneg _) (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity) hstep
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hgron
  rw [show (m : ℝ) * (L * h) = (m : ℝ) * L * h by ring] at hgron
  rw [show (q + 1) * m = q * m + m by ring]
  calc
    g m ≤ Real.exp ((m : ℝ) * L * h) * (g 0 + (m : ℝ) * (2 * M * h)) := hgron
    _ = Real.exp ((m : ℝ) * L * h) * g 0 + 2 * Real.exp ((m : ℝ) * L * h) * M * (m : ℝ) * h := by
        ring

private lemma sum_filter_pow_le_two_mul_of_window {q W : ℕ} {a B_win : ℝ}
    (hW_pos : 1 ≤ W) (ha_nn : 0 ≤ a) (ha_le : a ^ W ≤ 1 / 2) (hB_nn : 0 ≤ B_win)
    {P : ℕ → Bool}
    (hwin_card : ∀ s : ℕ,
      ((((Finset.range q).filter (fun j ↦ P j)).filter
        (fun j ↦ (q - 1 - j) / W = s)).card : ℝ) ≤ B_win) :
    (∑ j ∈ (Finset.range q).filter (fun j ↦ P j), a ^ (q - 1 - j)) ≤ 2 * B_win := by
  let S := (Finset.range q).filter (fun j ↦ P j)
  let K := q / W + 1
  have hmaps : ∀ j ∈ S, (q - 1 - j) / W ∈ Finset.range K := fun j hj ↦ by
    have hj_lt : j < q := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have : (q - 1 - j) / W ≤ q / W := Nat.div_le_div_right (by omega)
    rw [Finset.mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ s ∈ Finset.range K,
      (∑ j ∈ S.filter (fun j ↦ (q - 1 - j) / W = s), a ^ (q - 1 - j)) ≤
        B_win * (1 / 2 : ℝ) ^ s := by
    intro s _
    have hterm_s : ∀ j ∈ S.filter (fun j ↦ (q - 1 - j) / W = s),
        a ^ (q - 1 - j) ≤ (1 / 2 : ℝ) ^ s := by
      intro j hj
      have hdiv : (q - 1 - j) / W = s := (Finset.mem_filter.mp hj).2
      have hmul_Wr : s * W ≤ q - 1 - j := by rw [← hdiv]; exact Nat.div_mul_le_self _ _
      calc
        a ^ (q - 1 - j) ≤ a ^ (s * W) := by
            by_cases ha1 : a ≤ 1
            · exact pow_le_pow_of_le_one ha_nn ha1 hmul_Wr
            · push Not at ha1
              have hW1 : (1 : ℝ) < a ^ W := one_lt_pow₀ ha1 (by omega)
              linarith
        _ = (a ^ W) ^ s := by rw [mul_comm s W, pow_mul]
        _ ≤ (1 / 2 : ℝ) ^ s := pow_le_pow_left₀ (pow_nonneg ha_nn W) ha_le s
    calc
      (∑ j ∈ S.filter (fun j ↦ (q - 1 - j) / W = s), a ^ (q - 1 - j))
        ≤ ∑ _j ∈ S.filter (fun j ↦ (q - 1 - j) / W = s), (1 / 2 : ℝ) ^ s :=
          Finset.sum_le_sum hterm_s
      _ = ((S.filter (fun j ↦ (q - 1 - j) / W = s)).card : ℝ) * (1 / 2 : ℝ) ^ s := by simp
      _ ≤ B_win * (1 / 2 : ℝ) ^ s :=
          mul_le_mul_of_nonneg_right (hwin_card s) (by positivity)
  calc
    ∑ s ∈ Finset.range K, ∑ j ∈ S.filter (fun j ↦ (q - 1 - j) / W = s), a ^ (q - 1 - j)
      ≤ ∑ s ∈ Finset.range K, B_win * (1 / 2 : ℝ) ^ s := Finset.sum_le_sum hfib
    _ = B_win * ∑ s ∈ Finset.range K, (1 / 2 : ℝ) ^ s := by rw [Finset.mul_sum]
    _ ≤ B_win * 2 := mul_le_mul_of_nonneg_left
        (by linarith [geom_sum_le_inv_one_sub (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) K])
        hB_nn
    _ = 2 * B_win := by ring

/-- **Switched periodic discrete-time averaging under bounded physical-time switching frequency**:
when non-aligned blocks satisfy the affine switching-frequency bound
`((Finset.Ico q₁ q₂).filter (fun q ↦ ∃ r < m, ρ (q * m + r) ≠ ρ (q * m))).card`
`≤ N₀ + (m * h / τ_a) * (q₂ - q₁)`,
$\sigma_{\mathrm{act}}(q) = \mathrm{decide}(\rho(q m) \in P_{\mathrm{act}})$ satisfies
`PaperLib.Dynamics.HasOutageRatioBound _ η ν` with $\nu < 1$, and
$\lambda_{\mathrm{eff}} = \alpha (1 - \nu) - (\alpha + L) m h_0 / \tau_a > 0$, for all
$k \in \mathbb{N}$ we have
$\|x_k - \bar{x}_k\| \le C_K \exp(m \lambda_{\mathrm{eff}} h_0 - \lambda_{\mathrm{eff}} k h)
\|x_0 - \bar{x}_0\| + C_{\mathrm{sw}, 2} h$
and $x_k \in \mathrm{Metric.closedBall}\,x_c\,R$. -/
theorem norm_switchedPeriodicStepEuler_sub_averaged_le_of_dwell {ι : Type*} [DecidableEq ι]
    {F : ι → ℕ → E → E} {ρ : ℕ → ι} {m : ℕ} {R M L α h h₀ η ν N₀ τ_a : ℝ} {x_c x₀ xbar₀ : E}
    {P_act : Set ι} [DecidablePred (· ∈ P_act)]
    (hm : 1 ≤ m) (hper : ∀ p j x, F p (j + m) x = F p j x)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hα : 0 < α)
    (hh₀ : 0 < h) (hh_le : h ≤ h₀) (hmαh₀ : (m : ℝ) * α * h₀ ≤ 1)
    (hN₀ : 0 ≤ N₀) (hτ : 0 < τ_a)
    (hbound : ∀ p j, ∀ x ∈ Metric.closedBall x_c R, ‖F p j x‖ ≤ M)
    (hlip : ∀ p j, ∀ x ∈ Metric.closedBall x_c R, ∀ y ∈ Metric.closedBall x_c R,
      ‖F p j x - F p j y‖ ≤ L * ‖x - y‖)
    (hinv : ∀ p, ∀ x ∈ Metric.closedBall x_c R,
      x + h • averagedDrift (F p) m x ∈ Metric.closedBall x_c R)
    (hcontr_act : ∀ p ∈ P_act, ∀ x ∈ Metric.closedBall x_c R, ∀ y ∈ Metric.closedBall x_c R,
      ‖(x + h • averagedDrift (F p) m x) - (y + h • averagedDrift (F p) m y)‖ ≤
        (1 - α * h) * ‖x - y‖)
    (hnonexp_out : ∀ p ∉ P_act, ∀ x ∈ Metric.closedBall x_c R, ∀ y ∈ Metric.closedBall x_c R,
      ‖(x + h • averagedDrift (F p) m x) - (y + h • averagedDrift (F p) m y)‖ ≤ ‖x - y‖)
    (hσ : HasOutageRatioBound (fun q ↦ decide (ρ (q * m) ∈ P_act)) η ν) (hν : ν < 1)
    (hdwell : ∀ (q₁ q₂ : ℕ), q₁ ≤ q₂ →
      (((Finset.Ico q₁ q₂).filter (fun q ↦ ∃ r < m, ρ (q * m + r) ≠ ρ (q * m))).card : ℝ) ≤
        N₀ + (m : ℝ) * h / τ_a * ((q₂ : ℝ) - (q₁ : ℝ)))
    (hlam : 0 < α * (1 - ν) - (α + L) * (m : ℝ) * h₀ / τ_a)
    (hxbar₀ : xbar₀ ∈ Metric.closedBall x_c R)
    (hroom : ∀ k, ‖switchedAveragedStepEuler F ρ m h xbar₀ k - x_c‖ +
      Real.exp ((m : ℝ) * h₀ * (α * (η + N₀) + L * N₀)) *
        Real.exp ((m : ℝ) * (α * (1 - ν) - (α + L) * (m : ℝ) * h₀ / τ_a) * h₀) *
        ‖x₀ - xbar₀‖ +
      (2 * Real.exp ((m : ℝ) * h₀ * (α * (η + N₀) + L * N₀)) * L * M * (m : ℝ) /
          (α * (1 - ν) - (α + L) * (m : ℝ) * h₀ / τ_a) +
        4 * Real.exp ((m : ℝ) * h₀ * (α * (η + N₀) + L * N₀)) *
          Real.exp ((m : ℝ) * L * h₀) * M * (m : ℝ) *
          (N₀ + 1 / ((α * (1 - ν) - (α + L) * (m : ℝ) * h₀ / τ_a) * τ_a) +
            (m : ℝ) * h₀ / τ_a) + 2 * M * (m : ℝ)) * h +
      (m : ℝ) * h * M ≤ R) (k : ℕ) :
    let lam_eff := α * (1 - ν) - (α + L) * (m : ℝ) * h₀ / τ_a
    let C_K := Real.exp ((m : ℝ) * h₀ * (α * (η + N₀) + L * N₀))
    let C_sw2 := 2 * C_K * L * M * (m : ℝ) / lam_eff +
      4 * C_K * Real.exp ((m : ℝ) * L * h₀) * M * (m : ℝ) *
        (N₀ + 1 / (lam_eff * τ_a) + (m : ℝ) * h₀ / τ_a) + 2 * M * (m : ℝ)
    ‖switchedPeriodicStepEuler F ρ h x₀ k - switchedAveragedStepEuler F ρ m h xbar₀ k‖ ≤
        C_K * Real.exp ((m : ℝ) * lam_eff * h₀ - lam_eff * (k : ℝ) * h) * ‖x₀ - xbar₀‖ +
          C_sw2 * h ∧
      switchedPeriodicStepEuler F ρ h x₀ k ∈ Metric.closedBall x_c R := by
  dsimp only
  set lam_eff : ℝ := α * (1 - ν) - (α + L) * (m : ℝ) * h₀ / τ_a
  set C_K : ℝ := Real.exp ((m : ℝ) * h₀ * (α * (η + N₀) + L * N₀))
  set C_sw2 : ℝ := 2 * C_K * L * M * (m : ℝ) / lam_eff +
    4 * C_K * Real.exp ((m : ℝ) * L * h₀) * M * (m : ℝ) *
      (N₀ + 1 / (lam_eff * τ_a) + (m : ℝ) * h₀ / τ_a) + 2 * M * (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hh₀_nn : 0 ≤ h₀ := hh₀.le.trans hh_le
  have hmαh : (m : ℝ) * α * h ≤ 1 := by nlinarith [mul_pos hm_pos hα]
  have h1αh : 0 ≤ 1 - α * h := by nlinarith [mul_pos hα hh₀]
  have : 0 < 1 - ν := sub_pos.mpr hν
  have h1ν_le : 1 - ν ≤ 1 := by linarith [hσ.2.1]
  have hlam_le_α : lam_eff ≤ α * (1 - ν) := by
    have : 0 ≤ (α + L) * (m : ℝ) * h₀ / τ_a := by positivity
    linarith
  have hmlamh₀_le1 : (m : ℝ) * lam_eff * h₀ ≤ 1 := by
    have : (m : ℝ) * lam_eff * h₀ ≤ (m : ℝ) * (α * (1 - ν)) * h₀ := by gcongr
    have : (m : ℝ) * (α * (1 - ν)) * h₀ ≤ (m : ℝ) * α * h₀ := by
      calc
        (m : ℝ) * (α * (1 - ν)) * h₀ = (m : ℝ) * α * h₀ * (1 - ν) := by ring
        _ ≤ (m : ℝ) * α * h₀ * 1 := by gcongr
        _ = (m : ℝ) * α * h₀ := mul_one _
    linarith
  have hmlamh_le1 : (m : ℝ) * lam_eff * h ≤ 1 := by
    have : (m : ℝ) * lam_eff * h ≤ (m : ℝ) * lam_eff * h₀ := by gcongr
    linarith
  have hCK_ge1 : 1 ≤ C_K := Real.one_le_exp (by positivity [hσ.1])
  have hxbar_mem : ∀ j, switchedAveragedStepEuler F ρ m h xbar₀ j ∈ Metric.closedBall x_c R :=
    fun j ↦ by induction j with
      | zero => exact hxbar₀
      | succ j ih => rw [switchedAveragedStepEuler_succ]; exact hinv _ _ ih
  let σ_act : ℕ → Bool := fun q ↦ decide (ρ (q * m) ∈ P_act)
  let σ_align : ℕ → Bool := fun q ↦ decide (∀ r < m, ρ (q * m + r) = ρ (q * m))
  let σ_good : ℕ → Bool := fun q ↦ σ_align q && σ_act q
  set β : ℝ := (1 - α * h) ^ m
  set γ : ℝ := Real.exp ((m : ℝ) * L * h)
  have hβ_exp : β ≤ Real.exp (-((m : ℝ) * α * h)) :=
    one_sub_pow_le_exp_neg_mul m (by nlinarith [mul_pos hm_pos hα])
  have hout_align : ∀ q₁ q₂, q₁ ≤ q₂ →
      (outageCount σ_align q₁ q₂ : ℝ) ≤ N₀ + (m : ℝ) * h / τ_a * ((q₂ : ℝ) - (q₁ : ℝ)) := by
    intro q₁ q₂ hq
    have hfilt : outageFinset σ_align q₁ q₂ =
        (Finset.Ico q₁ q₂).filter (fun q ↦ ∃ r < m, ρ (q * m + r) ≠ ρ (q * m)) := by
      ext q
      simp only [outageFinset_apply, σ_align, decide_eq_false_iff_not, not_forall,
        Finset.mem_filter, Finset.mem_Ico, ne_eq, exists_prop, and_assoc]
    rw [outageCount_def, hfilt]; exact hdwell q₁ q₂ hq
  have hout_good : ∀ q₁ q₂, q₁ ≤ q₂ →
      (outageCount σ_good q₁ q₂ : ℝ) ≤
        (η + N₀) + (ν + (m : ℝ) * h / τ_a) * ((q₂ : ℝ) - (q₁ : ℝ)) := by
    intro q₁ q₂ hq
    have hsub : outageFinset σ_good q₁ q₂ ⊆
        outageFinset σ_act q₁ q₂ ∪ outageFinset σ_align q₁ q₂ := by
      intro q hq_mem
      simp only [outageFinset_apply, σ_good, Bool.and_eq_false_iff, Finset.mem_union] at hq_mem ⊢
      rcases hq_mem with ⟨h1, h2, h3 | h3⟩
      · exact Or.inr ⟨h1, h2, h3⟩
      · exact Or.inl ⟨h1, h2, h3⟩
    have hcard_r : (outageCount σ_good q₁ q₂ : ℝ) ≤
        (outageCount σ_act q₁ q₂ : ℝ) + (outageCount σ_align q₁ q₂ : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    linarith [hσ.outageCount_le hq, hout_align q₁ q₂ hq]
  have hprod_bound : ∀ q₁ q₂, q₁ ≤ q₂ →
      (∏ j ∈ Finset.Ico q₁ q₂, (if σ_good j then β else if σ_align j then (1 : ℝ) else γ)) ≤
        C_K * Real.exp (-((m : ℝ) * lam_eff * h * ((q₂ : ℝ) - (q₁ : ℝ)))) := by
    intro q₁ q₂ hq
    have hprod1 :
        (∏ j ∈ Finset.Ico q₁ q₂, (if σ_good j then β else if σ_align j then (1 : ℝ) else γ)) ≤
          (∏ j ∈ Finset.Ico q₁ q₂, (if σ_good j then Real.exp (-((m : ℝ) * α * h)) else 1)) *
            (∏ j ∈ Finset.Ico q₁ q₂, (if σ_align j then 1 else γ)) := by
      rw [← Finset.prod_mul_distrib]
      gcongr with j _
      cases ha : σ_align j <;> cases hb : σ_act j <;> simp [σ_good, ha, hb, hβ_exp]
    have hp1 : (∏ j ∈ Finset.Ico q₁ q₂, (if σ_good j then Real.exp (-((m : ℝ) * α * h)) else 1)) =
        Real.exp (-((m : ℝ) * α * h) * (activeCount σ_good q₁ q₂ : ℝ)) := by
      rw [prod_ite_eq_pow_activeCount, ← Real.exp_nat_mul, mul_comm]
    have hp2 : (∏ j ∈ Finset.Ico q₁ q₂, (if σ_align j then 1 else γ)) =
        Real.exp ((m : ℝ) * L * h * (outageCount σ_align q₁ q₂ : ℝ)) := by
      have hswap : ∀ j ∈ Finset.Ico q₁ q₂,
          (if σ_align j then (1 : ℝ) else γ) = (if !σ_align j then γ else 1) := by
        intro j _; cases σ_align j <;> simp
      rw [Finset.prod_congr rfl hswap, prod_ite_eq_pow_activeCount]
      have hact_out : activeCount (fun j ↦ !σ_align j) q₁ q₂ = outageCount σ_align q₁ q₂ := by
        simp
      rw [hact_out, ← Real.exp_nat_mul, mul_comm]
    rw [hp1, hp2, ← Real.exp_add] at hprod1
    have hact_good :
        ((q₂ : ℝ) - (q₁ : ℝ)) - ((η + N₀) + (ν + (m : ℝ) * h / τ_a) * ((q₂ : ℝ) - (q₁ : ℝ))) ≤
          (activeCount σ_good q₁ q₂ : ℝ) := by
      have hcast : (activeCount σ_good q₁ q₂ : ℝ) + (outageCount σ_good q₁ q₂ : ℝ) =
          (q₂ : ℝ) - (q₁ : ℝ) := by
        have : ((activeCount σ_good q₁ q₂ + outageCount σ_good q₁ q₂ : ℕ) : ℝ) =
            ((q₂ - q₁ : ℕ) : ℝ) := by exact_mod_cast activeCount_add_outageCount_eq σ_good q₁ q₂
        rwa [Nat.cast_add, Nat.cast_sub hq] at this
      linarith [hout_good q₁ q₂ hq]
    have hq_diff_nn : 0 ≤ (q₂ : ℝ) - (q₁ : ℝ) := by
      rw [sub_nonneg]; exact_mod_cast hq
    have hexp_bound :
        -((m : ℝ) * α * h) * (activeCount σ_good q₁ q₂ : ℝ) +
          (m : ℝ) * L * h * (outageCount σ_align q₁ q₂ : ℝ) ≤
        (m : ℝ) * h₀ * (α * (η + N₀) + L * N₀) - (m : ℝ) * lam_eff * h * ((q₂ : ℝ) - (q₁ : ℝ)) := by
      have h1 := mul_le_mul_of_nonpos_left hact_good
        (by nlinarith [mul_pos hm_pos (mul_pos hα hh₀)] : -((m : ℝ) * α * h) ≤ 0)
      have h2 := mul_le_mul_of_nonneg_left (hout_align q₁ q₂ hq)
        (by positivity : 0 ≤ (m : ℝ) * L * h)
      have h3 : (m : ℝ) * h * (α * (η + N₀) + L * N₀) ≤
          (m : ℝ) * h₀ * (α * (η + N₀) + L * N₀) := by
        have : 0 ≤ α * (η + N₀) + L * N₀ := by positivity [hσ.1]
        gcongr
      have h4 : (α + L) * (m : ℝ) * h / τ_a ≤ (α + L) * (m : ℝ) * h₀ / τ_a :=
        div_le_div_of_nonneg_right (by nlinarith [show 0 ≤ (α + L) * (m : ℝ) by positivity]) hτ.le
      have h5 : (m : ℝ) * lam_eff * h * ((q₂ : ℝ) - (q₁ : ℝ)) ≤
          (m : ℝ) * (α * (1 - ν) - (α + L) * (m : ℝ) * h / τ_a) * h * ((q₂ : ℝ) - (q₁ : ℝ)) := by
        have hle' : lam_eff ≤ α * (1 - ν) - (α + L) * (m : ℝ) * h / τ_a := by
          dsimp [lam_eff]; linarith
        gcongr
      calc
        -((m : ℝ) * α * h) * (activeCount σ_good q₁ q₂ : ℝ) +
            (m : ℝ) * L * h * (outageCount σ_align q₁ q₂ : ℝ)
          ≤ -((m : ℝ) * α * h) * (((q₂ : ℝ) - (q₁ : ℝ)) -
              ((η + N₀) + (ν + (m : ℝ) * h / τ_a) * ((q₂ : ℝ) - (q₁ : ℝ)))) +
            (m : ℝ) * L * h * (N₀ + (m : ℝ) * h / τ_a * ((q₂ : ℝ) - (q₁ : ℝ))) := add_le_add h1 h2
        _ = (m : ℝ) * h * (α * (η + N₀) + L * N₀) -
              (m : ℝ) * (α * (1 - ν) - (α + L) * (m : ℝ) * h / τ_a) * h *
                ((q₂ : ℝ) - (q₁ : ℝ)) := by ring
        _ ≤ (m : ℝ) * h₀ * (α * (η + N₀) + L * N₀) -
              (m : ℝ) * lam_eff * h * ((q₂ : ℝ) - (q₁ : ℝ)) := by linarith
    refine hprod1.trans ?_
    rw [show C_K * Real.exp (-((m : ℝ) * lam_eff * h * ((q₂ : ℝ) - (q₁ : ℝ)))) =
      Real.exp ((m : ℝ) * h₀ * (α * (η + N₀) + L * N₀) -
        (m : ℝ) * lam_eff * h * ((q₂ : ℝ) - (q₁ : ℝ))) by
      dsimp [C_K]; rw [← Real.exp_add, ← sub_eq_add_neg]]
    exact Real.exp_le_exp.mpr hexp_bound
  let d_blk : ℕ → ℝ := fun j ↦
    if σ_align j then L * M * (m : ℝ) ^ 2 * h ^ 2
    else 2 * Real.exp ((m : ℝ) * L * h₀) * M * (m : ℝ) * h
  obtain ⟨D_for, hD_for_eq⟩ : ∃ D_for : ℝ, D_for =
      (2 * C_K * L * M * (m : ℝ) / lam_eff +
        4 * C_K * Real.exp ((m : ℝ) * L * h₀) * M * (m : ℝ) *
          (N₀ + 1 / (lam_eff * τ_a) + (m : ℝ) * h₀ / τ_a)) * h := ⟨_, rfl⟩
  have hsum_for : ∀ q : ℕ,
      ∑ j ∈ Finset.range q,
        (∏ i ∈ Finset.Ico (j + 1) q,
          (if σ_good i then β else if σ_align i then (1 : ℝ) else γ)) * d_blk j ≤ D_for := by
    intro q
    let a : ℝ := Real.exp (-((m : ℝ) * lam_eff * h))
    have h1a_ge := one_sub_exp_neg_ge (by positivity : 0 ≤ (m : ℝ) * lam_eff * h) hmlamh_le1
    have ha_lt1 : a < 1 := by
      have : 0 < (m : ℝ) * lam_eff * h / 2 := by positivity
      dsimp [a]; linarith
    have hterm_le : ∀ j ∈ Finset.range q,
        (∏ i ∈ Finset.Ico (j + 1) q,
          (if σ_good i then β else if σ_align i then (1 : ℝ) else γ)) * d_blk j ≤
          C_K * a ^ (q - 1 - j) * d_blk j := by
      intro j hj
      have hj_lt : j < q := Finset.mem_range.mp hj
      have hp := hprod_bound (j + 1) q hj_lt
      have hcast : ((q : ℝ) - ((j + 1 : ℕ) : ℝ)) = ((q - 1 - j : ℕ) : ℝ) := by
        have hsub : q - 1 - j = q - (j + 1) := by omega
        rw [hsub, Nat.cast_sub hj_lt]
      have hapow : Real.exp (-((m : ℝ) * lam_eff * h * ((q : ℝ) - ((j + 1 : ℕ) : ℝ)))) =
          a ^ (q - 1 - j) := by
        rw [hcast, show -((m : ℝ) * lam_eff * h * ((q - 1 - j : ℕ) : ℝ)) =
          ((q - 1 - j : ℕ) : ℝ) * -((m : ℝ) * lam_eff * h) by ring]
        dsimp [a]; rw [← Real.exp_nat_mul]
      rw [hapow] at hp
      exact mul_le_mul_of_nonneg_right hp (by dsimp [d_blk]; split_ifs <;> positivity)
    have hsplit_sum :
        ∑ j ∈ Finset.range q, C_K * a ^ (q - 1 - j) * d_blk j =
          (∑ j ∈ (Finset.range q).filter (fun j ↦ σ_align j),
            C_K * a ^ (q - 1 - j) * (L * M * (m : ℝ) ^ 2 * h ^ 2)) +
          (∑ j ∈ (Finset.range q).filter (fun j ↦ !σ_align j),
            C_K * a ^ (q - 1 - j) * (2 * Real.exp ((m : ℝ) * L * h₀) * M * (m : ℝ) * h)) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range q) (fun j ↦ σ_align j)]
      congr 1
      · exact Finset.sum_congr rfl fun j hj ↦ by simp [d_blk, (Finset.mem_filter.mp hj).2]
      · refine Finset.sum_congr (by ext j; simp) fun j hj ↦ ?_
        have ha_j : σ_align j = false := by simpa using (Finset.mem_filter.mp hj).2
        simp [d_blk, ha_j]
    have halign_sum :
        (∑ j ∈ (Finset.range q).filter (fun j ↦ σ_align j),
          C_K * a ^ (q - 1 - j) * (L * M * (m : ℝ) ^ 2 * h ^ 2)) ≤
        2 * C_K * L * M * (m : ℝ) / lam_eff * h := by
      have hsub_le := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset (fun j ↦ σ_align j) (Finset.range q))
        (fun _ _ _ ↦ by positivity : ∀ i ∈ Finset.range q,
          i ∉ (Finset.range q).filter (fun j ↦ σ_align j) →
          0 ≤ C_K * a ^ (q - 1 - i) * (L * M * (m : ℝ) ^ 2 * h ^ 2))
      have hgeom :
          ∑ j ∈ Finset.range q, C_K * a ^ (q - 1 - j) * (L * M * (m : ℝ) ^ 2 * h ^ 2) =
            C_K * (L * M * (m : ℝ) ^ 2 * h ^ 2) * ∑ i ∈ Finset.range q, a ^ i := by
        have hrew :
            ∑ j ∈ Finset.range q, C_K * a ^ (q - 1 - j) * (L * M * (m : ℝ) ^ 2 * h ^ 2) =
              C_K * (L * M * (m : ℝ) ^ 2 * h ^ 2) * ∑ j ∈ Finset.range q, a ^ (q - 1 - j) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hrew, Finset.sum_range_reflect (fun i ↦ a ^ i) q]
      calc
        (∑ j ∈ (Finset.range q).filter (fun j ↦ σ_align j),
            C_K * a ^ (q - 1 - j) * (L * M * (m : ℝ) ^ 2 * h ^ 2))
          ≤ C_K * (L * M * (m : ℝ) ^ 2 * h ^ 2) * (1 / (1 - a)) :=
            hsub_le.trans
              (by rw [hgeom]; gcongr; exact geom_sum_le_inv_one_sub (Real.exp_pos _).le ha_lt1 q)
        _ ≤ C_K * (L * M * (m : ℝ) ^ 2 * h ^ 2) * (1 / ((m : ℝ) * lam_eff * h / 2)) := by
            gcongr
        _ = 2 * C_K * L * M * (m : ℝ) / lam_eff * h := by
            field_simp [hm_pos.ne', hlam.ne', hh₀.ne']
    obtain ⟨W, hW_eq⟩ : ∃ W : ℕ, W = Nat.ceil (1 / ((m : ℝ) * lam_eff * h)) := ⟨_, rfl⟩
    have hW_pos : 1 ≤ W := by
      have hpos : 0 < W := hW_eq ▸ Nat.ceil_pos.mpr (by positivity)
      omega
    have hW_ge : 1 ≤ (W : ℝ) * ((m : ℝ) * lam_eff * h) := by
      rw [hW_eq]; exact (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
    have hW_le : (W : ℝ) ≤ 1 / ((m : ℝ) * lam_eff * h) + 1 := by
      rw [hW_eq]; exact (Nat.ceil_lt_add_one (by positivity)).le
    obtain ⟨B_win, hB_win_eq⟩ : ∃ B_win : ℝ,
        B_win = N₀ + 1 / (lam_eff * τ_a) + (m : ℝ) * h₀ / τ_a := ⟨_, rfl⟩
    have hB_win_nn : 0 ≤ B_win := by rw [hB_win_eq]; positivity
    have hwin_card_le : ∀ s : ℕ,
        ((((Finset.range q).filter (fun j ↦ !σ_align j)).filter
          (fun j ↦ (q - 1 - j) / W = s)).card : ℝ) ≤ B_win := by
      intro s
      let q₁ := q - min q ((s + 1) * W)
      let q₂ := q - min q (s * W)
      have hsub_ico :
          ((Finset.range q).filter (fun j ↦ !σ_align j)).filter (fun j ↦ (q - 1 - j) / W = s) ⊆
            (Finset.Ico q₁ q₂).filter (fun j ↦ ∃ r < m, ρ (j * m + r) ≠ ρ (j * m)) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_range, σ_align, Bool.not_eq_true',
          decide_eq_false_iff_not, not_forall, Finset.mem_Ico, ne_eq, exists_prop] at hj ⊢
        rcases hj with ⟨⟨hj_lt, hnon⟩, hdiv⟩
        have hlo : s * W ≤ q - 1 - j := by rw [← hdiv]; exact Nat.div_mul_le_self _ _
        have hhi : q - 1 - j < (s + 1) * W := by
          rw [← hdiv, Nat.add_mul, one_mul]; exact Nat.lt_div_mul_add (by omega)
        refine ⟨⟨?_, ?_⟩, hnon⟩ <;> dsimp [q₁, q₂] <;> omega
      have hcard_r :
          ((((Finset.range q).filter (fun j ↦ !σ_align j)).filter
            (fun j ↦ (q - 1 - j) / W = s)).card : ℝ) ≤
          (((Finset.Ico q₁ q₂).filter (fun j ↦ ∃ r < m, ρ (j * m + r) ≠ ρ (j * m))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_ico
      have hW_add : (s + 1) * W = s * W + W := Nat.succ_mul s W
      have hq12 : q₁ ≤ q₂ := by simp only [q₁, q₂]; omega
      have hq_diff : ((q₂ : ℝ) - (q₁ : ℝ)) ≤ (W : ℝ) := by
        rw [← Nat.cast_sub hq12]; exact_mod_cast (by simp only [q₁, q₂]; omega : q₂ - q₁ ≤ W)
      have hmh_W : (m : ℝ) * h / τ_a * ((q₂ : ℝ) - (q₁ : ℝ)) ≤
          1 / (lam_eff * τ_a) + (m : ℝ) * h₀ / τ_a := by
        calc
          (m : ℝ) * h / τ_a * ((q₂ : ℝ) - (q₁ : ℝ))
            ≤ (m : ℝ) * h / τ_a * (1 / ((m : ℝ) * lam_eff * h) + 1) :=
              mul_le_mul_of_nonneg_left (hq_diff.trans hW_le) (by positivity)
          _ = 1 / (lam_eff * τ_a) + (m : ℝ) * h / τ_a := by
              field_simp [hm_pos.ne', hlam.ne', hh₀.ne', hτ.ne']
          _ ≤ 1 / (lam_eff * τ_a) + (m : ℝ) * h₀ / τ_a := by gcongr
      have hdw := hdwell q₁ q₂ hq12
      rw [hB_win_eq]; linarith
    have hexp1_le : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1) (Real.exp_pos (-1)).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul; linarith
    have haW_le : a ^ W ≤ 1 / 2 := by
      calc
        a ^ W = Real.exp (-((W : ℝ) * ((m : ℝ) * lam_eff * h))) := by
            dsimp [a]; rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ 1 / 2 := hexp1_le
    have hnon_pow_sum :
        (∑ j ∈ (Finset.range q).filter (fun j ↦ !σ_align j), a ^ (q - 1 - j)) ≤ 2 * B_win :=
      sum_filter_pow_le_two_mul_of_window hW_pos (Real.exp_pos _).le haW_le hB_win_nn hwin_card_le
    have hnon_sum :
        (∑ j ∈ (Finset.range q).filter (fun j ↦ !σ_align j),
          C_K * a ^ (q - 1 - j) * (2 * Real.exp ((m : ℝ) * L * h₀) * M * (m : ℝ) * h)) ≤
        4 * C_K * Real.exp ((m : ℝ) * L * h₀) * M * (m : ℝ) * B_win * h := by
      have hfac :
          (∑ j ∈ (Finset.range q).filter (fun j ↦ !σ_align j),
            C_K * a ^ (q - 1 - j) * (2 * Real.exp ((m : ℝ) * L * h₀) * M * (m : ℝ) * h)) =
          (C_K * (2 * Real.exp ((m : ℝ) * L * h₀) * M * (m : ℝ) * h)) *
            ∑ j ∈ (Finset.range q).filter (fun j ↦ !σ_align j), a ^ (q - 1 - j) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hfac]
      calc
        (C_K * (2 * Real.exp ((m : ℝ) * L * h₀) * M * (m : ℝ) * h)) *
            ∑ j ∈ (Finset.range q).filter (fun j ↦ !σ_align j), a ^ (q - 1 - j)
          ≤ (C_K * (2 * Real.exp ((m : ℝ) * L * h₀) * M * (m : ℝ) * h)) * (2 * B_win) :=
            mul_le_mul_of_nonneg_left hnon_pow_sum (by positivity)
        _ = 4 * C_K * Real.exp ((m : ℝ) * L * h₀) * M * (m : ℝ) * B_win * h := by ring
    calc
      ∑ j ∈ Finset.range q,
          (∏ i ∈ Finset.Ico (j + 1) q,
            (if σ_good i then β else if σ_align i then (1 : ℝ) else γ)) * d_blk j
        ≤ ∑ j ∈ Finset.range q, C_K * a ^ (q - 1 - j) * d_blk j := Finset.sum_le_sum hterm_le
      _ ≤ 2 * C_K * L * M * (m : ℝ) / lam_eff * h +
            4 * C_K * Real.exp ((m : ℝ) * L * h₀) * M * (m : ℝ) * B_win * h := by
          rw [hsplit_sum]; exact add_le_add halign_sum hnon_sum
      _ = D_for := by rw [hD_for_eq, hB_win_eq]; ring
  let e : ℕ → ℝ := fun j ↦
    ‖switchedPeriodicStepEuler F ρ h x₀ (j * m) - switchedAveragedStepEuler F ρ m h xbar₀ (j * m)‖
  have hblocks : ∀ q, e q ≤
      C_K * Real.exp (-((q : ℝ) * (m : ℝ) * lam_eff * h)) * ‖x₀ - xbar₀‖ + D_for := by
    refine block_induction_of_step
      (B := C_K * Real.exp ((m : ℝ) * lam_eff * h₀) * ‖x₀ - xbar₀‖ + C_sw2 * h) ?_ ?_ ?_
    · intro q
      have hexp_i : Real.exp (-((q : ℝ) * (m : ℝ) * lam_eff * h)) ≤
          Real.exp ((m : ℝ) * lam_eff * h₀) := by
        apply Real.exp_le_exp.mpr
        have : 0 ≤ (q : ℝ) * (m : ℝ) * lam_eff * h := by positivity
        have : 0 ≤ (m : ℝ) * lam_eff * h₀ := by positivity
        linarith
      have hfor_C : D_for ≤ C_sw2 * h := by
        rw [hD_for_eq]; dsimp [C_sw2]
        have : 0 ≤ 2 * M * (m : ℝ) * h := by positivity
        linarith [show (2 * C_K * L * M * (m : ℝ) / lam_eff +
          4 * C_K * Real.exp ((m : ℝ) * L * h₀) * M * (m : ℝ) *
            (N₀ + 1 / (lam_eff * τ_a) + (m : ℝ) * h₀ / τ_a) + 2 * M * (m : ℝ)) * h =
          (2 * C_K * L * M * (m : ℝ) / lam_eff +
            4 * C_K * Real.exp ((m : ℝ) * L * h₀) * M * (m : ℝ) *
              (N₀ + 1 / (lam_eff * τ_a) + (m : ℝ) * h₀ / τ_a)) * h + 2 * M * (m : ℝ) * h by ring]
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hexp_i (norm_nonneg (x₀ - xbar₀))) (zero_le_one.trans hCK_ge1)
      linarith
    · simp only [switchedPeriodicStepEuler_zero, switchedAveragedStepEuler_zero,
        Nat.cast_zero, zero_mul, neg_zero, Real.exp_zero, mul_one, e]
      have hD_nn : 0 ≤ D_for := by rw [hD_for_eq]; positivity
      linarith [le_mul_of_one_le_left (norm_nonneg (x₀ - xbar₀)) hCK_ge1]
    · intro j hj
      have hstep : ∀ i < j + 1, e (i + 1) ≤
          (if σ_good i then β else if σ_align i then (1 : ℝ) else γ) * e i + d_blk i := by
        intro i hi
        have hi_e := hj i (Nat.lt_succ_iff.mp hi)
        have hx_tri : ‖switchedPeriodicStepEuler F ρ h x₀ (i * m) - x_c‖ ≤
            e i + ‖switchedAveragedStepEuler F ρ m h xbar₀ (i * m) - x_c‖ := by
          simpa [e] using norm_add_le
            (switchedPeriodicStepEuler F ρ h x₀ (i * m) -
              switchedAveragedStepEuler F ρ m h xbar₀ (i * m))
            (switchedAveragedStepEuler F ρ m h xbar₀ (i * m) - x_c)
        have hx_rad : ‖switchedPeriodicStepEuler F ρ h x₀ (i * m) - x_c‖ +
            (m : ℝ) * h * M ≤ R := by linarith [hroom (i * m)]
        have hxbar_rad : ‖switchedAveragedStepEuler F ρ m h xbar₀ (i * m) - x_c‖ +
            (m : ℝ) * h * M ≤ R := by
          have : 0 ≤ C_K * Real.exp ((m : ℝ) * lam_eff * h₀) * ‖x₀ - xbar₀‖ + C_sw2 * h := by
            positivity
          linarith [hroom (i * m)]
        by_cases halign_i : ∀ r < m, ρ (i * m + r) = ρ (i * m)
        · have hσa : σ_align i = true := decide_eq_true halign_i
          have hblk := norm_switched_aligned_block_le hm hper hh₀ hM hL hmαh
            hbound hlip hinv hcontr_act hnonexp_out halign_i hx_rad (hxbar_mem (i * m))
          simpa [e, d_blk, σ_good, σ_act, hσa, β] using hblk
        · have hσa : σ_align i = false := decide_eq_false halign_i
          have hblk := norm_switched_nonaligned_block_le hm hh₀ hM hL hbound hlip hx_rad hxbar_rad
          have hml : Real.exp ((m : ℝ) * L * h) ≤ Real.exp ((m : ℝ) * L * h₀) :=
            Real.exp_le_exp.mpr (by gcongr)
          have hd_le : 2 * Real.exp ((m : ℝ) * L * h) * M * (m : ℝ) * h ≤
              2 * Real.exp ((m : ℝ) * L * h₀) * M * (m : ℝ) * h := by
            have : 0 ≤ 2 * M * (m : ℝ) * h := by positivity
            gcongr
          simp only [e, d_blk, σ_good, hσa, Bool.false_and, Bool.false_eq_true, ↓reduceIte, γ]
          exact hblk.trans (add_le_add_right hd_le _)
      have hrec := le_of_general_switched_perturbation
        (fun i ↦ by dsimp [σ_good]; split_ifs <;> positivity) hstep
      have he0 : e 0 = ‖x₀ - xbar₀‖ := by simp [e]
      rw [he0] at hrec
      have hp0 := hprod_bound 0 (j + 1) (Nat.zero_le _)
      simp only [Nat.cast_zero, sub_zero] at hp0
      rw [show -((m : ℝ) * lam_eff * h * ((j + 1 : ℕ) : ℝ)) =
        -(((j + 1 : ℕ) : ℝ) * (m : ℝ) * lam_eff * h) by ring] at hp0
      exact hrec.trans
        (add_le_add (mul_le_mul_of_nonneg_right hp0 (norm_nonneg _)) (hsum_for (j + 1)))
  have hres := block_decay_to_all_steps (x₀ := x₀) (xbar₀ := xbar₀)
    (A := C_K)
    (B := 2 * C_K * L * M * (m : ℝ) / lam_eff +
      4 * C_K * Real.exp ((m : ℝ) * L * h₀) * M * (m : ℝ) *
        (N₀ + 1 / (lam_eff * τ_a) + (m : ℝ) * h₀ / τ_a))
    hm hM hlam hh₀.le hh_le (Real.exp_pos _).le (by positivity)
    (fun (k₀ r : ℕ) hr ↦ norm_euler_rec_sub_block_start_le hh₀.le hM
      (switchedPeriodicStepEuler_succ F ρ h x₀) (fun j z hz ↦ hbound (ρ j) j z hz) hr)
    (fun (k₀ r : ℕ) hr ↦ norm_euler_rec_sub_block_start_le hh₀.le hM
      (switchedAveragedStepEuler_succ F ρ m h xbar₀)
      (fun j z hz ↦ norm_averagedDrift_le hm fun l _ ↦ hbound (ρ j) l z hz) hr)
    (fun j ↦ by
      linarith [hroom j, show (2 * C_K * L * M * (m : ℝ) / lam_eff +
        4 * C_K * Real.exp ((m : ℝ) * L * h₀) * M * (m : ℝ) *
          (N₀ + 1 / (lam_eff * τ_a) + (m : ℝ) * h₀ / τ_a) + 2 * M * (m : ℝ)) * h =
        D_for + 2 * M * (m : ℝ) * h by rw [hD_for_eq]; ring])
    (fun q ↦ (hblocks q).trans_eq (by rw [hD_for_eq])) k
  refine ⟨?_, hres.2⟩
  linarith [hres.1, show C_sw2 * h = D_for + 2 * M * (m : ℝ) * h by
    dsimp [C_sw2]; rw [hD_for_eq]; ring]

end SwitchedAveraging

section ObstructionWitness

/-- First mode $F_0(k, x) = -x + (-1)^k$ of the period-$2$ non-aligned switching obstruction
witness. -/
@[expose] noncomputable def nonalignedObstructionF0 (k : ℕ) (x : ℝ) : ℝ :=
  -x + (-1 : ℝ) ^ k

/-- Definitional unfolding of `PaperLib.Dynamics.nonalignedObstructionF0`. -/
lemma nonalignedObstructionF0_def (k : ℕ) (x : ℝ) :
    nonalignedObstructionF0 k x = -x + (-1 : ℝ) ^ k := rfl

/-- Evaluation of `PaperLib.Dynamics.nonalignedObstructionF0`. -/
@[simp, grind =]
lemma nonalignedObstructionF0_apply (k : ℕ) (x : ℝ) :
    nonalignedObstructionF0 k x = -x + (-1 : ℝ) ^ k := rfl

/-- Second mode $F_1(k, x) = -x - (-1)^k$ of the period-$2$ non-aligned switching obstruction
witness. -/
@[expose] noncomputable def nonalignedObstructionF1 (k : ℕ) (x : ℝ) : ℝ :=
  -x - (-1 : ℝ) ^ k

/-- Definitional unfolding of `PaperLib.Dynamics.nonalignedObstructionF1`. -/
lemma nonalignedObstructionF1_def (k : ℕ) (x : ℝ) :
    nonalignedObstructionF1 k x = -x - (-1 : ℝ) ^ k := rfl

/-- Evaluation of `PaperLib.Dynamics.nonalignedObstructionF1`. -/
@[simp, grind =]
lemma nonalignedObstructionF1_apply (k : ℕ) (x : ℝ) :
    nonalignedObstructionF1 k x = -x - (-1 : ℝ) ^ k := rfl

/-- Step-level switching signal $\rho(k) = \mathrm{decide}(k \bmod 2 = 0)$ selecting $F_0$ at
even steps and $F_1$ at odd steps. -/
@[expose] def nonalignedObstructionRho (k : ℕ) : Bool :=
  decide (k % 2 = 0)

/-- Definitional unfolding of `PaperLib.Dynamics.nonalignedObstructionRho`. -/
lemma nonalignedObstructionRho_def (k : ℕ) :
    nonalignedObstructionRho k = decide (k % 2 = 0) := rfl

/-- Evaluation of `PaperLib.Dynamics.nonalignedObstructionRho`. -/
@[simp, grind =]
lemma nonalignedObstructionRho_apply (k : ℕ) :
    nonalignedObstructionRho k = decide (k % 2 = 0) := rfl

/-- Exact closed-form formulas for the period-nonaligned switching obstruction witness:
starting at $x_0 = 0$ with period $m = 2$ and family
`fun b ↦ if b then nonalignedObstructionF0 else nonalignedObstructionF1`, the switched periodic
trajectory satisfies $x_k = 1 - (1 - h)^k$ while the switched averaged trajectory satisfies
$\bar{x}_k = 0$ for all $k \in \mathbb{N}$ and $h \in \mathbb{R}$. -/
theorem nonalignedObstruction_eq (h : ℝ) (k : ℕ) :
    let F : Bool → ℕ → ℝ → ℝ :=
      fun b ↦ if b then nonalignedObstructionF0 else nonalignedObstructionF1
    switchedPeriodicStepEuler F nonalignedObstructionRho h 0 k = 1 - (1 - h) ^ k ∧
      switchedAveragedStepEuler F nonalignedObstructionRho 2 h 0 k = 0 := by
  dsimp only
  induction k with
  | zero => simp
  | succ k ih =>
      obtain ⟨ihx, ihxbar⟩ := ih
      have hk_or : k % 2 = 0 ∨ k % 2 = 1 := by omega
      have hF_step :
          (if nonalignedObstructionRho k then nonalignedObstructionF0 else nonalignedObstructionF1)
            k (1 - (1 - h) ^ k) = -(1 - (1 - h) ^ k) + 1 := by
        rcases hk_or with hk0 | hk1
        · have hev : Even k := Nat.even_iff.mpr hk0
          simp [hk0, hev.neg_one_pow]
        · have hodd : Odd k := Nat.odd_iff.mpr hk1
          simp [hk1, hodd.neg_one_pow]
      have havg_zero : ∀ b : Bool,
          averagedDrift
            (if b then nonalignedObstructionF0 else nonalignedObstructionF1) 2 0 = 0 := by
        intro b
        cases b
        · simp only [averagedDrift_def, Finset.sum_range_succ, Finset.sum_range_zero,
            Bool.false_eq_true, ↓reduceIte, nonalignedObstructionF1_def, pow_zero, pow_one,
            neg_zero]
          norm_num
        · simp only [averagedDrift_def, Finset.sum_range_succ, Finset.sum_range_zero,
            ↓reduceIte, nonalignedObstructionF0_def, pow_zero, pow_one, neg_zero]
          norm_num
      refine ⟨?_, ?_⟩
      · rw [switchedPeriodicStepEuler_succ, ihx, hF_step, pow_succ']; ring
      · rw [switchedAveragedStepEuler_succ, ihxbar, havg_zero, smul_zero, add_zero]

/-- Asymptotic convergence $x_k \to 1 \ne 0 = \bar{x}_k$ as $k \to \infty$ for every step size
$0 < h < 2$ in the period-nonaligned switching obstruction witness. -/
theorem nonalignedObstruction_tendsto_atTop {h : ℝ} (hh₀ : 0 < h) (hh₂ : h < 2) :
    let F : Bool → ℕ → ℝ → ℝ :=
      fun b ↦ if b then nonalignedObstructionF0 else nonalignedObstructionF1
    Filter.Tendsto (switchedPeriodicStepEuler F nonalignedObstructionRho h 0)
        Filter.atTop (nhds 1) ∧
      ∀ k, switchedAveragedStepEuler F nonalignedObstructionRho 2 h 0 k = 0 := by
  dsimp only
  refine ⟨?_, fun k ↦ (nonalignedObstruction_eq h k).2⟩
  have habs : |1 - h| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hpow : Filter.Tendsto (fun k : ℕ ↦ (1 - h) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs
  have heq : switchedPeriodicStepEuler
      (fun b ↦ if b then nonalignedObstructionF0 else nonalignedObstructionF1)
      nonalignedObstructionRho h 0 = fun k : ℕ ↦ 1 - (1 - h) ^ k :=
    funext fun k ↦ (nonalignedObstruction_eq h k).1
  rw [heq]
  simpa using tendsto_const_nhds.sub hpow

/-- Finite-horizon $O(1)$ obstruction limit as $h \to 0^+$: for every fixed horizon $T > 0$,
$|x_{\lfloor T / h \rfloor} - \bar{x}_{\lfloor T / h \rfloor}| \to 1 - e^{-T} > 0$ as
$h \to 0^+$. -/
theorem nonalignedObstruction_tendsto_nhdsWithin {T : ℝ} (hT : 0 < T) :
    let F : Bool → ℕ → ℝ → ℝ :=
      fun b ↦ if b then nonalignedObstructionF0 else nonalignedObstructionF1
    0 < 1 - Real.exp (-T) ∧
      Filter.Tendsto
        (fun h : ℝ ↦
          |switchedPeriodicStepEuler F nonalignedObstructionRho h 0 (Nat.floor (T / h)) -
            switchedAveragedStepEuler F nonalignedObstructionRho 2 h 0 (Nat.floor (T / h))|)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - Real.exp (-T))) := by
  dsimp only
  refine ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hT)), ?_⟩
  have hid : Filter.Tendsto (fun h : ℝ ↦ h) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    continuous_id.continuousWithinAt
  have hnh : Filter.Tendsto (fun h : ℝ ↦ (Nat.floor (T / h) : ℝ) * h)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds T) := by
    have hev : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0),
        T - h ≤ (Nat.floor (T / h) : ℝ) * h ∧ (Nat.floor (T / h) : ℝ) * h ≤ T := by
      filter_upwards [Ioo_mem_nhdsGT hT] with h hh
      have hdiv_nn : 0 ≤ T / h := div_nonneg hT.le hh.1.le
      have h1 := (mul_lt_mul_of_pos_right (Nat.sub_one_lt_floor (T / h)) hh.1).le
      have h2 : (T / h - 1) * h = T - h := by field_simp [hh.1.ne']
      exact ⟨by linarith, (le_div_iff₀ hh.1).mp (Nat.floor_le hdiv_nn)⟩
    have hlow : Filter.Tendsto (fun h : ℝ ↦ T - h) (nhdsWithin 0 (Set.Ioi 0)) (nhds T) := by
      simpa using (tendsto_const_nhds (x := T)).sub hid
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
      (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)
  have hlog_lim : Filter.Tendsto (fun h : ℝ ↦ (Nat.floor (T / h) : ℝ) * Real.log (1 - h))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-T)) := by
    have hev : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0),
        -((Nat.floor (T / h) : ℝ) * h / (1 - h)) ≤ (Nat.floor (T / h) : ℝ) * Real.log (1 - h) ∧
          (Nat.floor (T / h) : ℝ) * Real.log (1 - h) ≤ -((Nat.floor (T / h) : ℝ) * h) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
      have h1h_pos : 0 < 1 - h := sub_pos.mpr hh.2
      have hlog_ub : Real.log (1 - h) ≤ -h := by
        have h2 := Real.log_le_log h1h_pos
          (by linarith [Real.add_one_le_exp (-h)] : 1 - h ≤ Real.exp (-h))
        rwa [Real.log_exp] at h2
      have hlog_lb : -(h / (1 - h)) ≤ Real.log (1 - h) := by
        have h1 : h / (1 - h) + 1 ≤ Real.exp (h / (1 - h)) := Real.add_one_le_exp _
        have h2 : h / (1 - h) + 1 = (1 - h)⁻¹ := by field_simp [h1h_pos.ne']; ring
        rw [h2] at h1
        have h3 := Real.log_le_log (inv_pos.mpr h1h_pos) h1
        rw [Real.log_exp, Real.log_inv] at h3
        linarith
      have hfl_nn : 0 ≤ (Nat.floor (T / h) : ℝ) := Nat.cast_nonneg _
      constructor
      · calc
          -((Nat.floor (T / h) : ℝ) * h / (1 - h))
            = (Nat.floor (T / h) : ℝ) * (-(h / (1 - h))) := by ring
          _ ≤ (Nat.floor (T / h) : ℝ) * Real.log (1 - h) :=
              mul_le_mul_of_nonneg_left hlog_lb hfl_nn
      · calc
          (Nat.floor (T / h) : ℝ) * Real.log (1 - h)
            ≤ (Nat.floor (T / h) : ℝ) * (-h) := mul_le_mul_of_nonneg_left hlog_ub hfl_nn
          _ = -((Nat.floor (T / h) : ℝ) * h) := by ring
    have h1h_lim : Filter.Tendsto (fun h : ℝ ↦ 1 - h) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hid
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using (hnh.div h1h_lim one_ne_zero).neg) hnh.neg
      (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)
  have hexp_lim : Filter.Tendsto (fun h : ℝ ↦ 1 - (1 - h) ^ Nat.floor (T / h))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - Real.exp (-T))) := by
    have hpow_lim : Filter.Tendsto (fun h : ℝ ↦ (1 - h) ^ Nat.floor (T / h))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (-T))) := by
      refine (Real.continuous_exp.continuousAt.tendsto.comp hlog_lim).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
      dsimp [Function.comp_def]
      rw [Real.exp_nat_mul, Real.exp_log (sub_pos.mpr hh.2)]
    exact tendsto_const_nhds.sub hpow_lim
  refine hexp_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
  have heq := nonalignedObstruction_eq h (Nat.floor (T / h))
  rw [heq.1, heq.2, sub_zero, abs_of_nonneg]
  have h1h_le1 : (1 - h) ^ Nat.floor (T / h) ≤ 1 :=
    pow_le_one₀ (by linarith [hh.2]) (by linarith [hh.1])
  linarith

end ObstructionWitness

end PaperLib.Dynamics
