module

public import Mathlib.Probability.IdentDistrib

import PaperLib.Dynamics.Flow.DiscreteAveraging.Basic
import Mathlib.Probability.StrongLaw

/-!
# Stochastic Periodic Averaging and Residue-Class Strong Law Bounds

This module develops discrete summation by parts, periodic stochastic and deterministic Euler
recurrences, finite-horizon $O(h)$ deterministic averaging estimates, and almost-sure and
in-probability convergence of stochastic periodic Euler schemes to their averaged drift system:

1. **Abel summation by parts**:
   The finite-range summation-by-parts identity `PaperLib.Dynamics.sum_range_mul_eq_abel` expressing
   $\sum_{i=0}^{p-1} a_i b_i$ in terms of the partial sums $A_n = \sum_{j=0}^{n-1} a_j$ and
   forward differences $b_{i+1} - b_i$.
2. **Periodic stochastic and deterministic Euler recurrences**:
   The stochastic Euler recursion `PaperLib.Dynamics.stochasticPeriodicEuler` driven by noise
   sequence $\xi_k(\omega)$, the period-averaged drift `PaperLib.Dynamics.stochasticAveragedDrift`,
   the averaged Euler recursion `PaperLib.Dynamics.stochasticAveragedEuler`, and the unaveraged
   deterministic periodic Euler recursion `PaperLib.Dynamics.deterministicPeriodicEuler`.
3. **Deterministic periodic $O(h)$ finite-horizon tracking**:
   The discrete Grönwall and Abel-summation error bound
   `PaperLib.Dynamics.norm_deterministicPeriodicEuler_sub_averaged_le` showing
   $|x^{\mathrm{det}}_k - \bar{x}_k| = O(h)$ uniformly for $0 \le k \le \lfloor N / h \rfloor$.
4. **Almost-sure uniform convergence and convergence in probability**:
   Applying Etemadi's strong law of large numbers `ProbabilityTheory.strong_law_ae` to each
   residue class $q \mapsto \xi_{q m + r}$ ($0 \le r < m$) and to $k \mapsto |\xi_k|$,
   `PaperLib.Dynamics.stochasticPeriodicEuler_ae_uniform_tendsto` proves that for $\mu$-almost every
   $\omega$, trajectories remain inside $[x_c - R, x_c + R]$ for sufficiently small $h > 0$
   and converge uniformly over $0 \le k \le \lfloor N / h \rfloor$ to the averaged Euler
   trajectory as $h \to 0^+$. `PaperLib.Dynamics.stochasticPeriodicEuler_tendsto_measure` deduces
   convergence in probability via dominated convergence on indicator functions.

## Main declarations

- `PaperLib.Dynamics.sum_range_mul_eq_abel`.
- `PaperLib.Dynamics.stochasticPeriodicEuler`, `PaperLib.Dynamics.stochasticPeriodicEuler_def`,
  `PaperLib.Dynamics.stochasticPeriodicEuler_zero`,
  `PaperLib.Dynamics.stochasticPeriodicEuler_succ`, `PaperLib.Dynamics.stochasticAveragedDrift`,
  `PaperLib.Dynamics.stochasticAveragedDrift_def`,
  `PaperLib.Dynamics.stochasticAveragedDrift_apply`, `PaperLib.Dynamics.stochasticAveragedEuler`,
  `PaperLib.Dynamics.stochasticAveragedEuler_def`,
  `PaperLib.Dynamics.stochasticAveragedEuler_zero`,
  `PaperLib.Dynamics.stochasticAveragedEuler_succ`,
  `PaperLib.Dynamics.deterministicPeriodicEuler`,
  `PaperLib.Dynamics.deterministicPeriodicEuler_def`,
  `PaperLib.Dynamics.deterministicPeriodicEuler_zero`,
  `PaperLib.Dynamics.deterministicPeriodicEuler_succ`,
  `PaperLib.Dynamics.stochasticPeriodicEuler_const_eq_deterministic`.
- `PaperLib.Dynamics.norm_deterministicPeriodicEuler_sub_averaged_le`.
- `PaperLib.Dynamics.stochasticPeriodicEuler_ae_uniform_tendsto`,
  `PaperLib.Dynamics.stochasticPeriodicEuler_tendsto_measure`.
-/

public section

noncomputable section

namespace PaperLib.Dynamics

/-! ### 1. Abel Summation by Parts -/

section AbelSummation

/-- Abel summation by parts over `Finset.range p` for `1 ≤ p`: with $A_n = \sum_{j=0}^{n-1} a_j$,
$\sum_{i=0}^{p-1} a_i b_i = A_p b_{p-1} - \sum_{i=0}^{p-2} A_{i+1} (b_{i+1} - b_i)$. -/
theorem sum_range_mul_eq_abel (a b : ℕ → ℝ) {p : ℕ} (hp : 1 ≤ p) :
    ∑ i ∈ Finset.range p, a i * b i =
      (∑ j ∈ Finset.range p, a j) * b (p - 1) -
        ∑ i ∈ Finset.range (p - 1), (∑ j ∈ Finset.range (i + 1), a j) * (b (i + 1) - b i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  induction m with
  | zero => simp
  | succ m ih =>
    have ih' := ih (Nat.le_add_left 1 m)
    have h1 : m + 1 - 1 = m := rfl
    have h2 : m + 2 - 1 = m + 1 := rfl
    rw [h1] at ih'
    rw [h2, Finset.sum_range_succ, ih', Finset.sum_range_succ (fun j ↦ a j) (m + 1),
      Finset.sum_range_succ (fun i ↦ (∑ j ∈ Finset.range (i + 1), a j) * (b (i + 1) - b i)) m]
    ring

end AbelSummation

/-! ### 2. Periodic Stochastic and Deterministic Euler Schemes -/

section PeriodicEulerSchemes

/-- Forward Euler discretization of the stochastic periodic recurrence
$x_{k+1} = x_k + h (f(k, x_k) + g(k, x_k)\,\xi_k(\omega))$ starting from $x_0$. -/
def stochasticPeriodicEuler {Ω : Type*} (f g : ℕ → ℝ → ℝ) (x₀ : ℝ) (ξ : ℕ → Ω → ℝ)
    (h : ℝ) (ω : Ω) : ℕ → ℝ
  | 0 => x₀
  | k + 1 =>
    let x := stochasticPeriodicEuler f g x₀ ξ h ω k
    x + h * (f k x + g k x * ξ k ω)

/-- Definitional unfolding of `PaperLib.Dynamics.stochasticPeriodicEuler`. -/
theorem stochasticPeriodicEuler_def {Ω : Type*} (f g : ℕ → ℝ → ℝ) (x₀ : ℝ) (ξ : ℕ → Ω → ℝ)
    (h : ℝ) (ω : Ω) :
    stochasticPeriodicEuler f g x₀ ξ h ω =
      Nat.rec x₀ (fun k x ↦ x + h * (f k x + g k x * ξ k ω)) := by
  ext k; induction k with | zero => rfl | succ k ih => simp [stochasticPeriodicEuler, ih]

/-- Initial condition at step `0` for `PaperLib.Dynamics.stochasticPeriodicEuler`. -/
@[simp, grind =]
theorem stochasticPeriodicEuler_zero {Ω : Type*} (f g : ℕ → ℝ → ℝ) (x₀ : ℝ) (ξ : ℕ → Ω → ℝ)
    (h : ℝ) (ω : Ω) :
    stochasticPeriodicEuler f g x₀ ξ h ω 0 = x₀ := by
  simp [stochasticPeriodicEuler]

/-- One-step update at `k + 1` for `PaperLib.Dynamics.stochasticPeriodicEuler`. -/
@[simp, grind =]
theorem stochasticPeriodicEuler_succ {Ω : Type*} (f g : ℕ → ℝ → ℝ) (x₀ : ℝ) (ξ : ℕ → Ω → ℝ)
    (h : ℝ) (ω : Ω) (k : ℕ) :
    stochasticPeriodicEuler f g x₀ ξ h ω (k + 1) =
      stochasticPeriodicEuler f g x₀ ξ h ω k +
        h * (f k (stochasticPeriodicEuler f g x₀ ξ h ω k) +
          g k (stochasticPeriodicEuler f g x₀ ξ h ω k) * ξ k ω) := by
  simp [stochasticPeriodicEuler]

/-- Period-averaged vector field $\frac{1}{m}\sum_{r=0}^{m-1} (f(r, x) + \mu_0 g(r, x))$. -/
def stochasticAveragedDrift (f g : ℕ → ℝ → ℝ) (μ₀ : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ r ∈ Finset.range m, (f r x + μ₀ * g r x)

/-- Definitional unfolding of `PaperLib.Dynamics.stochasticAveragedDrift`. -/
theorem stochasticAveragedDrift_def (f g : ℕ → ℝ → ℝ) (μ₀ : ℝ) (m : ℕ) :
    stochasticAveragedDrift f g μ₀ m =
      fun x ↦ (1 / (m : ℝ)) * ∑ r ∈ Finset.range m, (f r x + μ₀ * g r x) := by
  ext x; simp [stochasticAveragedDrift]

/-- Evaluation of `PaperLib.Dynamics.stochasticAveragedDrift`. -/
@[simp, grind =]
theorem stochasticAveragedDrift_apply (f g : ℕ → ℝ → ℝ) (μ₀ : ℝ) (m : ℕ) (x : ℝ) :
    stochasticAveragedDrift f g μ₀ m x =
      (1 / (m : ℝ)) * ∑ r ∈ Finset.range m, (f r x + μ₀ * g r x) := by
  simp [stochasticAveragedDrift]

/-- Forward Euler discretization of the period-averaged system
$\bar{x}_{k+1} = \bar{x}_k + h\,\bar{F}(\bar{x}_k)$ starting from $x_0$. -/
def stochasticAveragedEuler (f g : ℕ → ℝ → ℝ) (μ₀ : ℝ) (m : ℕ) (x₀ h : ℝ) : ℕ → ℝ
  | 0 => x₀
  | k + 1 =>
    let x := stochasticAveragedEuler f g μ₀ m x₀ h k
    x + h * stochasticAveragedDrift f g μ₀ m x

/-- Definitional unfolding of `PaperLib.Dynamics.stochasticAveragedEuler`. -/
theorem stochasticAveragedEuler_def (f g : ℕ → ℝ → ℝ) (μ₀ : ℝ) (m : ℕ) (x₀ h : ℝ) :
    stochasticAveragedEuler f g μ₀ m x₀ h =
      Nat.rec x₀ (fun _ x ↦ x + h * stochasticAveragedDrift f g μ₀ m x) := by
  ext k; induction k with | zero => rfl | succ k ih => simp [stochasticAveragedEuler, ih]

/-- Initial condition at step `0` for `PaperLib.Dynamics.stochasticAveragedEuler`. -/
@[simp, grind =]
theorem stochasticAveragedEuler_zero (f g : ℕ → ℝ → ℝ) (μ₀ : ℝ) (m : ℕ) (x₀ h : ℝ) :
    stochasticAveragedEuler f g μ₀ m x₀ h 0 = x₀ := by
  simp [stochasticAveragedEuler]

/-- One-step update at `k + 1` for `PaperLib.Dynamics.stochasticAveragedEuler`. -/
@[simp, grind =]
theorem stochasticAveragedEuler_succ (f g : ℕ → ℝ → ℝ) (μ₀ : ℝ) (m : ℕ) (x₀ h : ℝ) (k : ℕ) :
    stochasticAveragedEuler f g μ₀ m x₀ h (k + 1) =
      stochasticAveragedEuler f g μ₀ m x₀ h k +
        h * stochasticAveragedDrift f g μ₀ m (stochasticAveragedEuler f g μ₀ m x₀ h k) := by
  simp [stochasticAveragedEuler]

/-- Forward Euler discretization of the deterministic periodic system
$x^{\mathrm{det}}_{k+1} = x^{\mathrm{det}}_k + h (f(k, x^{\mathrm{det}}_k) +
\mu_0 g(k, x^{\mathrm{det}}_k))$ starting from $x_0$. -/
def deterministicPeriodicEuler (f g : ℕ → ℝ → ℝ) (μ₀ x₀ h : ℝ) : ℕ → ℝ
  | 0 => x₀
  | k + 1 =>
    let x := deterministicPeriodicEuler f g μ₀ x₀ h k
    x + h * (f k x + μ₀ * g k x)

/-- Definitional unfolding of `PaperLib.Dynamics.deterministicPeriodicEuler`. -/
theorem deterministicPeriodicEuler_def (f g : ℕ → ℝ → ℝ) (μ₀ x₀ h : ℝ) :
    deterministicPeriodicEuler f g μ₀ x₀ h =
      Nat.rec x₀ (fun k x ↦ x + h * (f k x + μ₀ * g k x)) := by
  ext k; induction k with | zero => rfl | succ k ih => simp [deterministicPeriodicEuler, ih]

/-- Initial condition at step `0` for `PaperLib.Dynamics.deterministicPeriodicEuler`. -/
@[simp, grind =]
theorem deterministicPeriodicEuler_zero (f g : ℕ → ℝ → ℝ) (μ₀ x₀ h : ℝ) :
    deterministicPeriodicEuler f g μ₀ x₀ h 0 = x₀ := by
  simp [deterministicPeriodicEuler]

/-- One-step update at `k + 1` for `PaperLib.Dynamics.deterministicPeriodicEuler`. -/
@[simp, grind =]
theorem deterministicPeriodicEuler_succ (f g : ℕ → ℝ → ℝ) (μ₀ x₀ h : ℝ) (k : ℕ) :
    deterministicPeriodicEuler f g μ₀ x₀ h (k + 1) =
      deterministicPeriodicEuler f g μ₀ x₀ h k +
        h * (f k (deterministicPeriodicEuler f g μ₀ x₀ h k) +
          μ₀ * g k (deterministicPeriodicEuler f g μ₀ x₀ h k)) := by
  simp [deterministicPeriodicEuler]

/-- With deterministic constant noise $\xi_k(\omega) = \mu_0$,
`PaperLib.Dynamics.stochasticPeriodicEuler` coincides identically with
`PaperLib.Dynamics.deterministicPeriodicEuler`. -/
theorem stochasticPeriodicEuler_const_eq_deterministic {Ω : Type*} (f g : ℕ → ℝ → ℝ)
    (μ₀ x₀ h : ℝ) (ω : Ω) (k : ℕ) :
    stochasticPeriodicEuler f g x₀ (fun _ _ ↦ μ₀) h ω k =
      deterministicPeriodicEuler f g μ₀ x₀ h k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [stochasticPeriodicEuler_succ, deterministicPeriodicEuler_succ, ih]; ring

end PeriodicEulerSchemes

/-! ### 3. Deterministic Periodic $O(h)$ Finite-Horizon Tracking -/

section DeterministicTracking

private lemma periodic_add_mul {α : Type*} {φ : ℕ → α} {m : ℕ}
    (hper : ∀ k, φ (k + m) = φ k) (k q : ℕ) : φ (k + q * m) = φ k := by
  induction q with | zero => simp | succ q ih => rw [Nat.succ_mul, ← add_assoc, hper, ih]

private lemma periodic_eq_mod {α : Type*} {φ : ℕ → α} {m : ℕ}
    (hper : ∀ k, φ (k + m) = φ k) (k : ℕ) : φ k = φ (k % m) := by
  have hdiv : k % m + (k / m) * m = k := by simpa [mul_comm] using Nat.mod_add_div k m
  conv_lhs => rw [← hdiv]
  exact periodic_add_mul hper (k % m) (k / m)

private lemma abs_le_of_periodic_lipschitz {φ : ℕ → ℝ → ℝ} {x_c R L : ℝ} {m : ℕ}
    (hm : 0 < m) (hR : 0 ≤ R) (hL : 0 ≤ L) (hper : ∀ k x, φ (k + m) x = φ k x)
    (hlip : ∀ k, ∀ x ∈ Set.Icc (x_c - R) (x_c + R), ∀ y ∈ Set.Icc (x_c - R) (x_c + R),
      |φ k x - φ k y| ≤ L * |x - y|)
    (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (x_c - R) (x_c + R)) :
    |φ k x| ≤ (∑ r ∈ Finset.range m, |φ r x_c|) + L * R := by
  have hxc : x_c ∈ Set.Icc (x_c - R) (x_c + R) := ⟨by linarith, by linarith⟩
  have hmod : φ k x = φ (k % m) x := periodic_eq_mod (φ := fun j ↦ φ j x) (fun j ↦ hper j x) k
  have hcenter : |φ (k % m) x_c| ≤ ∑ r ∈ Finset.range m, |φ r x_c| :=
    Finset.single_le_sum (fun r _ ↦ abs_nonneg (φ r x_c)) (Finset.mem_range.mpr (Nat.mod_lt k hm))
  have hdist : |x - x_c| ≤ R := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  calc
    |φ k x| = |(φ (k % m) x - φ (k % m) x_c) + φ (k % m) x_c| := by rw [hmod]; ring_nf
    _ ≤ |φ (k % m) x - φ (k % m) x_c| + |φ (k % m) x_c| := abs_add_le _ _
    _ ≤ L * |x - x_c| + ∑ r ∈ Finset.range m, |φ r x_c| :=
        add_le_add (hlip (k % m) x hx x_c hxc) hcenter
    _ ≤ (∑ r ∈ Finset.range m, |φ r x_c|) + L * R := by nlinarith

private lemma combined_lipschitz {f g : ℕ → ℝ → ℝ} {μ₀ x_c R Lf Lg : ℝ}
    (hf_lip : ∀ k, ∀ x ∈ Set.Icc (x_c - R) (x_c + R), ∀ y ∈ Set.Icc (x_c - R) (x_c + R),
      |f k x - f k y| ≤ Lf * |x - y|)
    (hg_lip : ∀ k, ∀ x ∈ Set.Icc (x_c - R) (x_c + R), ∀ y ∈ Set.Icc (x_c - R) (x_c + R),
      |g k x - g k y| ≤ Lg * |x - y|)
    (k : ℕ) {x y : ℝ} (hx : x ∈ Set.Icc (x_c - R) (x_c + R))
    (hy : y ∈ Set.Icc (x_c - R) (x_c + R)) :
    |(f k x + μ₀ * g k x) - (f k y + μ₀ * g k y)| ≤ (Lf + |μ₀| * Lg) * |x - y| := by
  have h1 := hf_lip k x hx y hy
  have h2 := mul_le_mul_of_nonneg_left (hg_lip k x hx y hy) (abs_nonneg μ₀)
  have h3 := abs_add_le (f k x - f k y) (μ₀ * (g k x - g k y))
  rw [abs_mul] at h3
  have heq : (f k x + μ₀ * g k x) - (f k y + μ₀ * g k y) =
      (f k x - f k y) + μ₀ * (g k x - g k y) := by ring
  rw [heq]
  linarith [show Lf * |x - y| + |μ₀| * (Lg * |x - y|) = (Lf + |μ₀| * Lg) * |x - y| by ring]

private lemma combined_bound {f g : ℕ → ℝ → ℝ} {μ₀ x_c R Mf Mg : ℝ}
    (hf_bound : ∀ k, ∀ x ∈ Set.Icc (x_c - R) (x_c + R), |f k x| ≤ Mf)
    (hg_bound : ∀ k, ∀ x ∈ Set.Icc (x_c - R) (x_c + R), |g k x| ≤ Mg)
    (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (x_c - R) (x_c + R)) :
    |f k x + μ₀ * g k x| ≤ Mf + |μ₀| * Mg := by
  have h1 := hf_bound k x hx
  have h2 := mul_le_mul_of_nonneg_left (hg_bound k x hx) (abs_nonneg μ₀)
  have h3 := abs_add_le (f k x) (μ₀ * g k x)
  rw [abs_mul] at h3
  linarith

private lemma averagedDrift_bound {f g : ℕ → ℝ → ℝ} {μ₀ x_c R Mf Mg : ℝ} {m : ℕ}
    (hm : 0 < m)
    (hf_bound : ∀ k, ∀ x ∈ Set.Icc (x_c - R) (x_c + R), |f k x| ≤ Mf)
    (hg_bound : ∀ k, ∀ x ∈ Set.Icc (x_c - R) (x_c + R), |g k x| ≤ Mg)
    {x : ℝ} (hx : x ∈ Set.Icc (x_c - R) (x_c + R)) :
    |stochasticAveragedDrift f g μ₀ m x| ≤ Mf + |μ₀| * Mg := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [stochasticAveragedDrift_apply, abs_mul, abs_of_pos (one_div_pos.mpr hm_pos)]
  calc
    (1 / (m : ℝ)) * |∑ r ∈ Finset.range m, (f r x + μ₀ * g r x)|
      ≤ (1 / (m : ℝ)) * ∑ _r ∈ Finset.range m, (Mf + |μ₀| * Mg) :=
        mul_le_mul_of_nonneg_left
          ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun r _ ↦ combined_bound hf_bound hg_bound r hx))
          (one_div_nonneg.mpr hm_pos.le)
    _ = Mf + |μ₀| * Mg := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hm_pos.ne']

private lemma abs_sum_abel_lipschitz_le {a b : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    {h C₁ C₂ M_b L_b : ℝ} (hh : 0 ≤ h) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hLb : 0 ≤ L_b)
    (hA : ∀ q ≤ n, |∑ j ∈ Finset.range q, a j| ≤ C₁ + C₂ * (q : ℝ))
    (hb_end : |b (n - 1)| ≤ M_b)
    (hb_diff : ∀ j < n - 1, |b (j + 1) - b j| ≤ L_b * h) :
    h * |∑ j ∈ Finset.range n, a j * b j| ≤
      (h * C₁ + (n : ℝ) * h * C₂) * (M_b + (n : ℝ) * h * L_b) := by
  rw [sum_range_mul_eq_abel a b hn]
  have hAn : h * |∑ j ∈ Finset.range n, a j| ≤ h * C₁ + (n : ℝ) * h * C₂ :=
    (mul_le_mul_of_nonneg_left (hA n le_rfl) hh).trans_eq (by ring)
  have hdiff_sum :
      h * |∑ j ∈ Finset.range (n - 1), (∑ i ∈ Finset.range (j + 1), a i) * (b (j + 1) - b j)| ≤
        ((n : ℝ) * h) * ((h * C₁ + (n : ℝ) * h * C₂) * L_b) := by
    calc
      h * |∑ j ∈ Finset.range (n - 1), (∑ i ∈ Finset.range (j + 1), a i) * (b (j + 1) - b j)|
        ≤ ∑ j ∈ Finset.range (n - 1),
            (h * |∑ i ∈ Finset.range (j + 1), a i|) * |b (j + 1) - b j| := by
          refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hh).trans_eq ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [abs_mul]; ring
      _ ≤ ∑ _j ∈ Finset.range (n - 1), (h * C₁ + (n : ℝ) * h * C₂) * (L_b * h) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_lt : j < n - 1 := Finset.mem_range.mp hj
          have hAj : h * |∑ i ∈ Finset.range (j + 1), a i| ≤ h * C₁ + (n : ℝ) * h * C₂ := by
            have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
            calc
              h * |∑ i ∈ Finset.range (j + 1), a i|
                ≤ h * (C₁ + C₂ * ((j + 1 : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_left (hA (j + 1) (by omega)) hh
              _ ≤ h * (C₁ + C₂ * (n : ℝ)) := by gcongr
              _ = h * C₁ + (n : ℝ) * h * C₂ := by ring
          exact mul_le_mul hAj (hb_diff j hj_lt) (abs_nonneg _) (by positivity)
      _ ≤ ((n : ℝ) * h) * ((h * C₁ + (n : ℝ) * h * C₂) * L_b) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hsub_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 1)
          calc
            ((n - 1 : ℕ) : ℝ) * ((h * C₁ + (n : ℝ) * h * C₂) * (L_b * h))
              ≤ (n : ℝ) * ((h * C₁ + (n : ℝ) * h * C₂) * (L_b * h)) := by gcongr
            _ = ((n : ℝ) * h) * ((h * C₁ + (n : ℝ) * h * C₂) * L_b) := by ring
  have hsub := abs_sub ((∑ j ∈ Finset.range n, a j) * b (n - 1))
    (∑ j ∈ Finset.range (n - 1), (∑ i ∈ Finset.range (j + 1), a i) * (b (j + 1) - b j))
  rw [abs_mul] at hsub
  calc
    h * |_ - _| ≤ (h * |∑ j ∈ Finset.range n, a j|) * |b (n - 1)| +
        h * |∑ j ∈ Finset.range (n - 1),
          (∑ i ∈ Finset.range (j + 1), a i) * (b (j + 1) - b j)| := by nlinarith
    _ ≤ (h * C₁ + (n : ℝ) * h * C₂) * M_b +
        ((n : ℝ) * h) * ((h * C₁ + (n : ℝ) * h * C₂) * L_b) :=
      add_le_add (mul_le_mul hAn hb_end (abs_nonneg _) (by positivity)) hdiff_sum
    _ = (h * C₁ + (n : ℝ) * h * C₂) * (M_b + (n : ℝ) * h * L_b) := by ring

private lemma weighted_gronwall_bound {w d : ℕ → ℝ} {h Δ Λ : ℝ} {k : ℕ}
    (hh : 0 ≤ h) (hΔ : 0 ≤ Δ) (hw : ∀ j, 0 ≤ w j) (hd : ∀ j, 0 ≤ d j)
    (hw_sum : h * ∑ j ∈ Finset.range k, w j ≤ Λ)
    (hstep : ∀ n ≤ k, d n ≤ h * (∑ j ∈ Finset.range n, w j * d j) + Δ) :
    d k ≤ (1 + Λ * Real.exp Λ) * Δ := by
  let W : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range n, w j * d j
  let d' : ℕ → ℝ := fun j ↦ if j < k then w j * Δ else w j * d j
  have hW_bound := le_of_discrete_gronwall (e := W) (c := fun j ↦ h * w j) (d := d')
    (by simp [W]) (fun j ↦ mul_nonneg hh (hw j))
    (fun j ↦ by
      simp only [d']; split_ifs; exacts [mul_nonneg (hw j) hΔ, mul_nonneg (hw j) (hd j)])
    (fun j ↦ by
      have hrec : W (j + 1) = W j + w j * d j := Finset.sum_range_succ (fun i ↦ w i * d i) j
      by_cases hj : j < k
      · simp only [d', hj, ↓reduceIte]
        nlinarith [mul_le_mul_of_nonneg_left (hstep j hj.le) (hw j)]
      · simp only [d', hj, ↓reduceIte]
        have hW_nn : 0 ≤ W j := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hd i)
        nlinarith [mul_nonneg hh (hw j)])
    k
  have : 0 ≤ Λ := (mul_nonneg hh (Finset.sum_nonneg fun j _ ↦ hw j)).trans hw_sum
  have hsum_d' : h * ∑ j ∈ Finset.range k, d' j ≤ Λ * Δ := by
    calc
      h * ∑ j ∈ Finset.range k, d' j ≤ (h * ∑ j ∈ Finset.range k, w j) * Δ := by
        rw [mul_assoc, Finset.sum_mul]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) hh
        simp [d', Finset.mem_range.mp hj]
      _ ≤ Λ * Δ := mul_le_mul_of_nonneg_right hw_sum hΔ
  have hhWk : h * W k ≤ Real.exp Λ * (Λ * Δ) := by
    have h1 := mul_le_mul_of_nonneg_left hW_bound hh
    simp only [W, Finset.range_zero, Finset.sum_empty, zero_add] at h1
    have h2 : Real.exp (∑ j ∈ Finset.range k, h * w j) * (h * ∑ j ∈ Finset.range k, d' j) ≤
        Real.exp Λ * (Λ * Δ) :=
      mul_le_mul (Real.exp_le_exp.mpr (by simpa [Finset.mul_sum] using hw_sum)) hsum_d'
        (mul_nonneg hh (Finset.sum_nonneg fun j _ ↦ by
          simp only [d']; split_ifs; exacts [mul_nonneg (hw j) hΔ, mul_nonneg (hw j) (hd j)]))
        (Real.exp_pos _).le
    linarith [show h * (Real.exp (∑ j ∈ Finset.range k, h * w j) * ∑ j ∈ Finset.range k, d' j) =
      Real.exp (∑ j ∈ Finset.range k, h * w j) * (h * ∑ j ∈ Finset.range k, d' j) by ring]
  linarith [hstep k le_rfl, show (1 + Λ * Real.exp Λ) * Δ = Real.exp Λ * (Λ * Δ) + Δ by ring]

private lemma deterministicPeriodicEuler_sub_eq_sum (f g : ℕ → ℝ → ℝ) (μ₀ x₀ h : ℝ) (k : ℕ) :
    deterministicPeriodicEuler f g μ₀ x₀ h k - x₀ =
      h * ∑ j ∈ Finset.range k,
        (f j (deterministicPeriodicEuler f g μ₀ x₀ h j) +
          μ₀ * g j (deterministicPeriodicEuler f g μ₀ x₀ h j)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [deterministicPeriodicEuler_succ, Finset.sum_range_succ, mul_add]; linarith

private lemma stochasticAveragedEuler_sub_eq_sum (f g : ℕ → ℝ → ℝ) (μ₀ : ℝ) (m : ℕ)
    (x₀ h : ℝ) (k : ℕ) :
    stochasticAveragedEuler f g μ₀ m x₀ h k - x₀ =
      h * ∑ j ∈ Finset.range k,
        stochasticAveragedDrift f g μ₀ m (stochasticAveragedEuler f g μ₀ m x₀ h j) := by
  induction k with
  | zero => simp
  | succ k ih => rw [stochasticAveragedEuler_succ, Finset.sum_range_succ, mul_add]; linarith

private lemma residue_centered_partial_sum_le {m r : ℕ} (hm : 0 < m) (hr : r < m) (n : ℕ) :
    |∑ j ∈ Finset.range n, ((if j % m = r then (1 : ℝ) else 0) - 1 / (m : ℝ))| ≤ (m : ℝ) := by
  let a : ℕ → ℝ := fun j ↦ (if j % m = r then (1 : ℝ) else 0) - 1 / (m : ℝ)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ha_zero : ∑ s ∈ Finset.range m, a s = 0 := by
    have hcongr : ∑ s ∈ Finset.range m, (if s % m = r then (1 : ℝ) else 0) =
        ∑ s ∈ Finset.range m, (if s = r then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun s hs ↦ by rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hs)]
    simp only [a, Finset.sum_sub_distrib, hcongr, Finset.sum_ite_eq' (Finset.range m) r,
      Finset.mem_range.mpr hr, ↓reduceIte, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hm_pos.ne']; ring
  have ha_bound : ∀ j, |a j| ≤ 1 := fun j ↦ by
    have h1 : (1 : ℝ) / m ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hm)
    by_cases hj : j % m = r
    · simp only [a, hj, ↓reduceIte]; rw [abs_le]
      constructor <;> linarith [one_div_nonneg.mpr hm_pos.le]
    · simp only [a, hj, ↓reduceIte, zero_sub, abs_neg,
        abs_of_nonneg (one_div_nonneg.mpr hm_pos.le)]
      exact h1
  simpa [a, mul_one] using
    abs_sum_Ico_le_of_periodic hm (fun j ↦ by simp [a, Nat.add_mod_right]) ha_zero ha_bound 0 n

private lemma abs_sum_centered_periodic_along_traj_le
    {f g : ℕ → ℝ → ℝ} {μ₀ x₀ h x_c R N Lf Lg Mf Mg : ℝ} {m : ℕ}
    (hm : 0 < m) (hN : 0 ≤ N) (hLf : 0 ≤ Lf) (hLg : 0 ≤ Lg)
    (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg) (hh : 0 < h)
    (hf_per : ∀ k x, f (k + m) x = f k x) (hg_per : ∀ k x, g (k + m) x = g k x)
    (hf_lip : ∀ k, ∀ x ∈ Set.Icc (x_c - R) (x_c + R), ∀ y ∈ Set.Icc (x_c - R) (x_c + R),
      |f k x - f k y| ≤ Lf * |x - y|)
    (hg_lip : ∀ k, ∀ x ∈ Set.Icc (x_c - R) (x_c + R), ∀ y ∈ Set.Icc (x_c - R) (x_c + R),
      |g k x - g k y| ≤ Lg * |x - y|)
    (hf_bound : ∀ k, ∀ x ∈ Set.Icc (x_c - R) (x_c + R), |f k x| ≤ Mf)
    (hg_bound : ∀ k, ∀ x ∈ Set.Icc (x_c - R) (x_c + R), |g k x| ≤ Mg)
    (hx_avg : ∀ k ≤ Nat.floor (N / h),
      stochasticAveragedEuler f g μ₀ m x₀ h k ∈ Set.Icc (x_c - R) (x_c + R))
    {k : ℕ} (hk : k ≤ Nat.floor (N / h)) :
    h * |∑ j ∈ Finset.range k,
        ((f j (stochasticAveragedEuler f g μ₀ m x₀ h j) +
            μ₀ * g j (stochasticAveragedEuler f g μ₀ m x₀ h j)) -
          stochasticAveragedDrift f g μ₀ m (stochasticAveragedEuler f g μ₀ m x₀ h j))| ≤
      h * (2 * (m : ℝ) ^ 2 * (Mf + |μ₀| * Mg) * (1 + (Lf + |μ₀| * Lg) * N)) := by
  let LF : ℝ := Lf + |μ₀| * Lg
  let MF : ℝ := Mf + |μ₀| * Mg
  have hLF : 0 ≤ LF := add_nonneg hLf (mul_nonneg (abs_nonneg μ₀) hLg)
  have : 0 ≤ MF := add_nonneg hMf (mul_nonneg (abs_nonneg μ₀) hMg)
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [Finset.range_zero, Finset.sum_empty, abs_zero, mul_zero]; positivity
  · have hkh_le : (k : ℝ) * h ≤ N :=
      (le_div_iff₀ hh).mp ((Nat.cast_le.mpr hk).trans (Nat.floor_le (div_nonneg hN hh.le)))
    let xbar : ℕ → ℝ := stochasticAveragedEuler f g μ₀ m x₀ h
    let Ftilde : ℕ → ℝ → ℝ := fun r x ↦
      (f r x + μ₀ * g r x) - stochasticAveragedDrift f g μ₀ m x
    have hFtilde_bound :
        ∀ r, ∀ x ∈ Set.Icc (x_c - R) (x_c + R), |Ftilde r x| ≤ 2 * MF := fun r x hx ↦
      (abs_sub _ _).trans (by
        linarith [combined_bound (μ₀ := μ₀) hf_bound hg_bound r hx,
          averagedDrift_bound (μ₀ := μ₀) hm hf_bound hg_bound hx])
    have hFtilde_lip : ∀ r, ∀ x ∈ Set.Icc (x_c - R) (x_c + R),
        ∀ y ∈ Set.Icc (x_c - R) (x_c + R), |Ftilde r x - Ftilde r y| ≤ 2 * LF * |x - y| := by
      intro r x hx y hy
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have havg_lip : |stochasticAveragedDrift f g μ₀ m x - stochasticAveragedDrift f g μ₀ m y| ≤
          LF * |x - y| := by
        rw [stochasticAveragedDrift_apply, stochasticAveragedDrift_apply, ← mul_sub, abs_mul,
          abs_of_pos (one_div_pos.mpr hm_pos), ← Finset.sum_sub_distrib]
        calc
          (1 / (m : ℝ)) * |∑ s ∈ Finset.range m, ((f s x + μ₀ * g s x) - (f s y + μ₀ * g s y))|
            ≤ (1 / (m : ℝ)) * ∑ _s ∈ Finset.range m, LF * |x - y| :=
              mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun s _ ↦ combined_lipschitz hf_lip hg_lip s hx hy))
                (one_div_nonneg.mpr hm_pos.le)
          _ = LF * |x - y| := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hm_pos.ne']
      calc
        |Ftilde r x - Ftilde r y|
          = |((f r x + μ₀ * g r x) - (f r y + μ₀ * g r y)) -
              (stochasticAveragedDrift f g μ₀ m x - stochasticAveragedDrift f g μ₀ m y)| := by
            simp only [Ftilde]; ring_nf
        _ ≤ LF * |x - y| + LF * |x - y| :=
            (abs_sub _ _).trans (add_le_add (combined_lipschitz hf_lip hg_lip r hx hy) havg_lip)
        _ = 2 * LF * |x - y| := by ring
    have hdecomp : ∀ j, Ftilde j (xbar j) =
        ∑ r ∈ Finset.range m,
          ((if j % m = r then (1 : ℝ) else 0) - 1 / (m : ℝ)) * Ftilde r (xbar j) := by
      intro j
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hper_F : Ftilde j (xbar j) = Ftilde (j % m) (xbar j) := by
        simp only [Ftilde]
        rw [periodic_eq_mod (φ := fun s ↦ f s (xbar j)) (fun s ↦ hf_per s (xbar j)) j,
          periodic_eq_mod (φ := fun s ↦ g s (xbar j)) (fun s ↦ hg_per s (xbar j)) j]
      have hsum_zero : ∑ r ∈ Finset.range m, Ftilde r (xbar j) = 0 := by
        simp only [Ftilde, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, stochasticAveragedDrift_apply]
        field_simp [hm_pos.ne']; ring
      have hite : ∀ r ∈ Finset.range m,
          (if j % m = r then (1 : ℝ) else 0) * Ftilde r (xbar j) =
            if j % m = r then Ftilde r (xbar j) else 0 := fun r _ ↦ by split_ifs <;> ring
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq (Finset.range m) (j % m),
        ← Finset.mul_sum, hsum_zero]
      simp [Finset.mem_range.mpr (Nat.mod_lt j hm), ← hper_F]
    have hswap : ∑ j ∈ Finset.range k, Ftilde j (xbar j) =
        ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range k,
          ((if j % m = r then (1 : ℝ) else 0) - 1 / (m : ℝ)) * Ftilde r (xbar j) := by
      simp_rw [hdecomp]; rw [Finset.sum_comm]
    calc
      h * |∑ j ∈ Finset.range k, Ftilde j (xbar j)|
        ≤ ∑ r ∈ Finset.range m, h * |∑ j ∈ Finset.range k,
            ((if j % m = r then (1 : ℝ) else 0) - 1 / (m : ℝ)) * Ftilde r (xbar j)| := by
          rw [hswap, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hh.le
      _ ≤ ∑ _r ∈ Finset.range m, h * (2 * (m : ℝ) * MF * (1 + LF * N)) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have h1 := abs_sum_abel_lipschitz_le
            (b := fun j ↦ Ftilde r (xbar j)) (M_b := 2 * MF) (L_b := 2 * LF * MF)
            hk_pos hh.le (Nat.cast_nonneg m) le_rfl (by positivity)
            (fun q _ ↦
              (residue_centered_partial_sum_le hm (Finset.mem_range.mp hr) q).trans_eq (by ring))
            (hFtilde_bound r (xbar (k - 1)) (hx_avg (k - 1) (by omega)))
            (fun j hj ↦ by
              have hstep : |xbar (j + 1) - xbar j| ≤ MF * h := by
                have heq : xbar (j + 1) - xbar j =
                    h * stochasticAveragedDrift f g μ₀ m (xbar j) := by
                  simp only [xbar, stochasticAveragedEuler_succ]; ring
                rw [heq, abs_mul, abs_of_pos hh]
                nlinarith [averagedDrift_bound (μ₀ := μ₀) hm hf_bound hg_bound
                  (hx_avg j (by omega))]
              exact (hFtilde_lip r (xbar (j + 1)) (hx_avg (j + 1) (by omega))
                (xbar j) (hx_avg j (by omega))).trans (by nlinarith))
          calc
            h * |∑ j ∈ Finset.range k, _ * _|
              ≤ (h * (m : ℝ) + (k : ℝ) * h * 0) * (2 * MF + (k : ℝ) * h * (2 * LF * MF)) := h1
            _ = h * (2 * (m : ℝ) * MF * (1 + LF * ((k : ℝ) * h))) := by ring
            _ ≤ h * (2 * (m : ℝ) * MF * (1 + LF * N)) := by gcongr
      _ = h * (2 * (m : ℝ) ^ 2 * MF * (1 + LF * N)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Finite-horizon $O(h)$ deterministic tracking bound: for $m$-periodic $L_f$- and
$L_g$-Lipschitz fields bounded by $M_f, M_g$ on $[x_c - R, x_c + R]$, the unaveraged Euler
iterates $x^{\mathrm{det}}_k$ track the averaged Euler iterates $\bar{x}_k$ within
$O(h)$ uniformly for $0 \le k \le \lfloor N / h \rfloor$. -/
theorem norm_deterministicPeriodicEuler_sub_averaged_le
    {f g : ℕ → ℝ → ℝ} {μ₀ x₀ h x_c R N Lf Lg Mf Mg : ℝ} {m : ℕ}
    (hm : 0 < m) (hN : 0 ≤ N) (hLf : 0 ≤ Lf) (hLg : 0 ≤ Lg)
    (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg) (hh : 0 < h)
    (hf_per : ∀ k x, f (k + m) x = f k x) (hg_per : ∀ k x, g (k + m) x = g k x)
    (hf_lip : ∀ k, ∀ x ∈ Set.Icc (x_c - R) (x_c + R), ∀ y ∈ Set.Icc (x_c - R) (x_c + R),
      |f k x - f k y| ≤ Lf * |x - y|)
    (hg_lip : ∀ k, ∀ x ∈ Set.Icc (x_c - R) (x_c + R), ∀ y ∈ Set.Icc (x_c - R) (x_c + R),
      |g k x - g k y| ≤ Lg * |x - y|)
    (hf_bound : ∀ k, ∀ x ∈ Set.Icc (x_c - R) (x_c + R), |f k x| ≤ Mf)
    (hg_bound : ∀ k, ∀ x ∈ Set.Icc (x_c - R) (x_c + R), |g k x| ≤ Mg)
    (hx_avg : ∀ k ≤ Nat.floor (N / h),
      stochasticAveragedEuler f g μ₀ m x₀ h k ∈ Set.Icc (x_c - R) (x_c + R))
    (hx_det : ∀ k ≤ Nat.floor (N / h),
      deterministicPeriodicEuler f g μ₀ x₀ h k ∈ Set.Icc (x_c - R) (x_c + R))
    {k : ℕ} (hk : k ≤ Nat.floor (N / h)) :
    |deterministicPeriodicEuler f g μ₀ x₀ h k -
        stochasticAveragedEuler f g μ₀ m x₀ h k| ≤
      h * (2 * (m : ℝ) ^ 2 * (Mf + |μ₀| * Mg) * (1 + (Lf + |μ₀| * Lg) * N) *
        (1 + (Lf + |μ₀| * Lg) * N * Real.exp ((Lf + |μ₀| * Lg) * N))) := by
  let LF : ℝ := Lf + |μ₀| * Lg
  let MF : ℝ := Mf + |μ₀| * Mg
  let C₀ : ℝ := 2 * (m : ℝ) ^ 2 * MF * (1 + LF * N)
  have hLF : 0 ≤ LF := add_nonneg hLf (mul_nonneg (abs_nonneg μ₀) hLg)
  have : 0 ≤ MF := add_nonneg hMf (mul_nonneg (abs_nonneg μ₀) hMg)
  have hC₀ : 0 ≤ C₀ := by positivity
  let xdet : ℕ → ℝ := deterministicPeriodicEuler f g μ₀ x₀ h
  let xbar : ℕ → ℝ := stochasticAveragedEuler f g μ₀ m x₀ h
  let err : ℕ → ℝ := fun j ↦ |xdet j - xbar j|
  have hkh_le : (k : ℝ) * h ≤ N :=
    (le_div_iff₀ hh).mp ((Nat.cast_le.mpr hk).trans (Nat.floor_le (div_nonneg hN hh.le)))
  have hw_sum : h * ∑ _j ∈ Finset.range k, LF ≤ LF * N := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; nlinarith
  have herr_le : ∀ n ≤ k, err n ≤ h * (∑ j ∈ Finset.range n, LF * err j) + h * C₀ := by
    intro n hn
    have hn' : n ≤ Nat.floor (N / h) := hn.trans hk
    have hdiff : xdet n - xbar n =
        h * ∑ j ∈ Finset.range n,
          ((f j (xdet j) + μ₀ * g j (xdet j)) - (f j (xbar j) + μ₀ * g j (xbar j))) +
        h * ∑ j ∈ Finset.range n,
          ((f j (xbar j) + μ₀ * g j (xbar j)) - stochasticAveragedDrift f g μ₀ m (xbar j)) := by
      have h1 := deterministicPeriodicEuler_sub_eq_sum f g μ₀ x₀ h n
      have h2 := stochasticAveragedEuler_sub_eq_sum f g μ₀ m x₀ h n
      have hsub : xdet n - xbar n = (xdet n - x₀) - (xbar n - x₀) := by ring
      rw [hsub, h1, h2, ← mul_sub, ← Finset.sum_sub_distrib, ← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hlip_sum :
        |∑ j ∈ Finset.range n,
            ((f j (xdet j) + μ₀ * g j (xdet j)) - (f j (xbar j) + μ₀ * g j (xbar j)))| ≤
          ∑ j ∈ Finset.range n, LF * err j :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦
        combined_lipschitz hf_lip hg_lip j
          (hx_det j ((Finset.mem_range.mp hj).le.trans hn'))
          (hx_avg j ((Finset.mem_range.mp hj).le.trans hn')))
    have hcen_sum := abs_sum_centered_periodic_along_traj_le hm hN hLf hLg hMf hMg hh
      hf_per hg_per hf_lip hg_lip hf_bound hg_bound hx_avg hn'
    dsimp only [err]; rw [hdiff]
    calc
      |_ + _| ≤ h * |∑ j ∈ Finset.range n,
              ((f j (xdet j) + μ₀ * g j (xdet j)) - (f j (xbar j) + μ₀ * g j (xbar j)))| +
            h * |∑ j ∈ Finset.range n,
              ((f j (xbar j) + μ₀ * g j (xbar j)) -
                stochasticAveragedDrift f g μ₀ m (xbar j))| := by
          have := abs_add_le
            (h * ∑ j ∈ Finset.range n,
              ((f j (xdet j) + μ₀ * g j (xdet j)) - (f j (xbar j) + μ₀ * g j (xbar j))))
            (h * ∑ j ∈ Finset.range n,
              ((f j (xbar j) + μ₀ * g j (xbar j)) - stochasticAveragedDrift f g μ₀ m (xbar j)))
          rw [abs_mul, abs_mul, abs_of_pos hh] at this; exact this
      _ ≤ h * (∑ j ∈ Finset.range n, LF * err j) + h * C₀ :=
          add_le_add (mul_le_mul_of_nonneg_left hlip_sum hh.le) hcen_sum
  have hgron := weighted_gronwall_bound (d := err) hh.le (mul_nonneg hh.le hC₀)
    (fun _ ↦ hLF) (fun _ ↦ abs_nonneg _) hw_sum herr_le
  exact hgron.trans_eq (by dsimp only [C₀, LF, MF]; ring)

private lemma deterministicPeriodicEuler_mem_Icc_of_small_h
    {f g : ℕ → ℝ → ℝ} {μ₀ x₀ h x_c R N δ Lf Lg Mf Mg : ℝ} {m : ℕ}
    (hm : 0 < m) (hN : 0 ≤ N) (hδ : 0 ≤ δ) (hLf : 0 ≤ Lf) (hLg : 0 ≤ Lg)
    (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg) (hh : 0 < h)
    (hf_per : ∀ k x, f (k + m) x = f k x) (hg_per : ∀ k x, g (k + m) x = g k x)
    (hf_lip : ∀ k, ∀ x ∈ Set.Icc (x_c - R) (x_c + R), ∀ y ∈ Set.Icc (x_c - R) (x_c + R),
      |f k x - f k y| ≤ Lf * |x - y|)
    (hg_lip : ∀ k, ∀ x ∈ Set.Icc (x_c - R) (x_c + R), ∀ y ∈ Set.Icc (x_c - R) (x_c + R),
      |g k x - g k y| ≤ Lg * |x - y|)
    (hf_bound : ∀ k, ∀ x ∈ Set.Icc (x_c - R) (x_c + R), |f k x| ≤ Mf)
    (hg_bound : ∀ k, ∀ x ∈ Set.Icc (x_c - R) (x_c + R), |g k x| ≤ Mg)
    (hx_avg : ∀ k ≤ Nat.floor (N / h),
      stochasticAveragedEuler f g μ₀ m x₀ h k ∈ Set.Icc (x_c - R + δ) (x_c + R - δ))
    (hh_small : h * (2 * (m : ℝ) ^ 2 * (Mf + |μ₀| * Mg) * (1 + (Lf + |μ₀| * Lg) * N) *
      (1 + (Lf + |μ₀| * Lg) * N * Real.exp ((Lf + |μ₀| * Lg) * N)) +
      2 * (Mf + |μ₀| * Mg)) ≤ δ) :
    ∀ k ≤ Nat.floor (N / h),
      deterministicPeriodicEuler f g μ₀ x₀ h k ∈ Set.Icc (x_c - R) (x_c + R) := by
  let C_det := 2 * (m : ℝ) ^ 2 * (Mf + |μ₀| * Mg) * (1 + (Lf + |μ₀| * Lg) * N) *
    (1 + (Lf + |μ₀| * Lg) * N * Real.exp ((Lf + |μ₀| * Lg) * N))
  let MF := Mf + |μ₀| * Mg
  have hx_avg_wide : ∀ k ≤ Nat.floor (N / h),
      stochasticAveragedEuler f g μ₀ m x₀ h k ∈ Set.Icc (x_c - R) (x_c + R) := fun k hk ↦
    ⟨by linarith [(hx_avg k hk).1], by linarith [(hx_avg k hk).2]⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simpa using hx_avg_wide 0 hk
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
      have hj_lt : j < Nat.floor (N / h) := Nat.lt_of_succ_le hk
      let N' : ℝ := (j : ℝ) * h
      have hN' : 0 ≤ N' := by positivity
      have hN'_le : N' ≤ N :=
        (le_div_iff₀ hh).mp
          ((Nat.cast_le.mpr hj_lt.le).trans (Nat.floor_le (div_nonneg hN hh.le)))
      have hj_floor : Nat.floor (N' / h) = j := by
        have hdiv : N' / h = (j : ℝ) := by simp only [N']; field_simp [hh.ne']
        rw [hdiv, Nat.floor_natCast]
      have herr_j : |deterministicPeriodicEuler f g μ₀ x₀ h j -
          stochasticAveragedEuler f g μ₀ m x₀ h j| ≤ h * C_det := by
        have htrack := norm_deterministicPeriodicEuler_sub_averaged_le hm hN' hLf hLg hMf hMg hh
          hf_per hg_per hf_lip hg_lip hf_bound hg_bound
          (fun i hi ↦ hx_avg_wide i (Nat.le_trans (hi.trans_eq hj_floor) hj_lt.le))
          (fun i hi ↦ ih i (Nat.lt_succ_of_le (hi.trans_eq hj_floor))
            (Nat.le_trans (hi.trans_eq hj_floor) hj_lt.le))
          hj_floor.symm.le
        have hC_mono :
            2 * (m : ℝ) ^ 2 * MF * (1 + (Lf + |μ₀| * Lg) * N') *
              (1 + (Lf + |μ₀| * Lg) * N' * Real.exp ((Lf + |μ₀| * Lg) * N')) ≤ C_det := by
          dsimp only [C_det, MF]; gcongr
        exact htrack.trans (mul_le_mul_of_nonneg_left hC_mono hh.le)
      have hstep_diff : |deterministicPeriodicEuler f g μ₀ x₀ h (j + 1) -
          stochasticAveragedEuler f g μ₀ m x₀ h (j + 1)| ≤ δ := by
        have heq : deterministicPeriodicEuler f g μ₀ x₀ h (j + 1) -
            stochasticAveragedEuler f g μ₀ m x₀ h (j + 1) =
            (deterministicPeriodicEuler f g μ₀ x₀ h j -
              stochasticAveragedEuler f g μ₀ m x₀ h j) +
              h * ((f j (deterministicPeriodicEuler f g μ₀ x₀ h j) +
                μ₀ * g j (deterministicPeriodicEuler f g μ₀ x₀ h j)) -
                stochasticAveragedDrift f g μ₀ m
                  (stochasticAveragedEuler f g μ₀ m x₀ h j)) := by
          simp only [deterministicPeriodicEuler_succ, stochasticAveragedEuler_succ]; ring
        have h1 := combined_bound (μ₀ := μ₀) hf_bound hg_bound j
          (ih j (Nat.lt_succ_self j) hj_lt.le)
        have h2 := averagedDrift_bound (μ₀ := μ₀) hm hf_bound hg_bound (hx_avg_wide j hj_lt.le)
        calc
          |deterministicPeriodicEuler f g μ₀ x₀ h (j + 1) -
              stochasticAveragedEuler f g μ₀ m x₀ h (j + 1)|
            ≤ |deterministicPeriodicEuler f g μ₀ x₀ h j -
                stochasticAveragedEuler f g μ₀ m x₀ h j| +
              h * (|f j (deterministicPeriodicEuler f g μ₀ x₀ h j) +
                  μ₀ * g j (deterministicPeriodicEuler f g μ₀ x₀ h j)| +
                |stochasticAveragedDrift f g μ₀ m
                  (stochasticAveragedEuler f g μ₀ m x₀ h j)|) := by
              rw [heq]
              have htri := abs_add_le
                (deterministicPeriodicEuler f g μ₀ x₀ h j -
                  stochasticAveragedEuler f g μ₀ m x₀ h j)
                (h * ((f j (deterministicPeriodicEuler f g μ₀ x₀ h j) +
                    μ₀ * g j (deterministicPeriodicEuler f g μ₀ x₀ h j)) -
                  stochasticAveragedDrift f g μ₀ m
                    (stochasticAveragedEuler f g μ₀ m x₀ h j)))
              rw [abs_mul, abs_of_pos hh] at htri
              have hsub := abs_sub
                (f j (deterministicPeriodicEuler f g μ₀ x₀ h j) +
                  μ₀ * g j (deterministicPeriodicEuler f g μ₀ x₀ h j))
                (stochasticAveragedDrift f g μ₀ m
                  (stochasticAveragedEuler f g μ₀ m x₀ h j))
              nlinarith
          _ ≤ h * C_det + h * (MF + MF) :=
              add_le_add herr_j (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hh.le)
          _ ≤ δ := by linarith [show h * C_det + h * (MF + MF) = h * (C_det + 2 * MF) by ring]
      have havg_succ := hx_avg (j + 1) hk
      have hdiff_abs := abs_le.mp hstep_diff
      exact ⟨by linarith [havg_succ.1, hdiff_abs.1], by linarith [havg_succ.2, hdiff_abs.2]⟩

end DeterministicTracking

/-! ### 4. Residue-Class SLLN, Almost-Sure Uniform Convergence, and Convergence in Probability -/

section StochasticAveragingConvergence

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Function

private lemma residue_slln_ae
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : ℕ → Ω → ℝ} {m : ℕ} (hm : 0 < m)
    (hint : Integrable (ξ 0) μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on ξ))
    (hident : ∀ k, IdentDistrib (ξ k) (ξ 0) μ μ) :
    ∀ᵐ ω ∂μ,
      (∀ r < m, Tendsto (fun q : ℕ ↦ (q : ℝ)⁻¹ * ∑ i ∈ Finset.range q, ξ (i * m + r) ω)
        atTop (nhds (∫ ω', ξ 0 ω' ∂μ))) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |ξ k ω|)
        atTop (nhds (∫ ω', |ξ 0 ω'| ∂μ)) := by
  have hres : ∀ r < m, ∀ᵐ ω ∂μ,
      Tendsto (fun q : ℕ ↦ (q : ℝ)⁻¹ * ∑ i ∈ Finset.range q, ξ (i * m + r) ω)
        atTop (nhds (∫ ω', ξ 0 ω' ∂μ)) := by
    intro r _
    let Y : ℕ → Ω → ℝ := fun q ω ↦ ξ (q * m + r) ω
    have hlaw := strong_law_ae Y (by simpa [Y] using (hident r).integrable_iff.mpr hint)
      (fun q₁ q₂ hne ↦ hindep (fun heq ↦ hne (by nlinarith)))
      (fun q ↦ by simpa [Y] using (hident (q * m + r)).trans (hident r).symm)
    have hmean : ∫ ω', Y 0 ω' ∂μ = ∫ ω', ξ 0 ω' ∂μ := by simpa [Y] using (hident r).integral_eq
    filter_upwards [hlaw] with ω hω
    rw [hmean] at hω
    exact hω
  have hres_all : ∀ᵐ ω ∂μ, ∀ r < m,
      Tendsto (fun q : ℕ ↦ (q : ℝ)⁻¹ * ∑ i ∈ Finset.range q, ξ (i * m + r) ω)
        atTop (nhds (∫ ω', ξ 0 ω' ∂μ)) := by
    have hball := (ae_ball_iff (Finset.countable_toSet (Finset.range m))).mpr fun r hr ↦
      hres r (Finset.mem_range.mp hr)
    filter_upwards [hball] with ω hω r hr
    exact hω r (Finset.mem_range.mpr hr)
  have habs_law : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |ξ k ω|)
        atTop (nhds (∫ ω', |ξ 0 ω'| ∂μ)) := by
    let Z : ℕ → Ω → ℝ := fun k ω ↦ ‖ξ k ω‖
    simpa [Z, Real.norm_eq_abs] using strong_law_ae Z hint.norm
      (fun i j hij ↦ (hindep hij).comp measurable_norm measurable_norm)
      (fun k ↦ (hident k).comp measurable_norm)
  filter_upwards [hres_all, habs_law] with ω h1 h2
  exact ⟨h1, h2⟩

private lemma sum_range_residue_eq_sum_quot {m r : ℕ} (hm : 0 < m) (hr : r < m)
    (η : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, (if j % m = r then η j else 0) =
      ∑ q ∈ Finset.range ((n + (m - 1 - r)) / m), η (q * m + r) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ ↦ j / m) ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨hj_lt, hj_mod⟩ := Finset.mem_filter.mp hj
    have hj_lt' : j < n := Finset.mem_range.mp hj_lt
    have hdiv := Nat.div_add_mod' j m
    refine Finset.mem_range.mpr ((Nat.lt_div_iff_mul_lt hm).mpr ?_)
    omega
  · intro j₁ hj₁ j₂ hj₂ heq
    have h1 := Nat.div_add_mod' j₁ m
    have h2 := Nat.div_add_mod' j₂ m
    rw [heq, (Finset.mem_filter.mp hj₁).2] at h1
    rw [(Finset.mem_filter.mp hj₂).2] at h2
    omega
  · intro q hq
    have hmul_le : (q + 1) * m ≤ n + (m - 1 - r) :=
      (Nat.mul_le_mul_right m (Nat.succ_le_of_lt (Finset.mem_range.mp hq))).trans
        (Nat.div_mul_le_self _ m)
    refine ⟨q * m + r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
    · have : (q + 1) * m = q * m + m := Nat.succ_mul q m
      omega
    · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    · rw [add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hr, zero_add]
  · intro j hj
    have hdiv := Nat.div_add_mod' j m
    rw [← (Finset.mem_filter.mp hj).2, hdiv]

private lemma exists_linear_bound_of_cesaro_tendsto {u : ℕ → ℝ}
    (htend : Tendsto (fun q : ℕ ↦ (q : ℝ)⁻¹ * ∑ i ∈ Finset.range q, u i) atTop (nhds 0))
    {ε' : ℝ} (hε' : 0 < ε') :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ q : ℕ, |∑ i ∈ Finset.range q, u i| ≤ C₁ + ε' * (q : ℝ) := by
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨Q₀, hQ₀⟩ := htend ε' hε'
  let C₁ : ℝ := ∑ j ∈ Finset.range Q₀, |∑ i ∈ Finset.range j, u i|
  have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  refine ⟨C₁, hC₁, fun q ↦ ?_⟩
  by_cases hq : q < Q₀
  · have hle : |∑ i ∈ Finset.range q, u i| ≤ C₁ :=
      Finset.single_le_sum (f := fun j ↦ |∑ i ∈ Finset.range j, u i|)
        (fun j _ ↦ abs_nonneg _) (Finset.mem_range.mpr hq)
    linarith [mul_nonneg hε'.le (Nat.cast_nonneg (α := ℝ) q)]
  · push Not at hq
    rcases Nat.eq_zero_or_pos q with rfl | hq_pos
    · simp [hC₁]
    · have hdist := hQ₀ q hq
      have hq_pos_r : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr hq_pos_r)] at hdist
      have h1 : (q : ℝ) * ((q : ℝ)⁻¹ * |∑ i ∈ Finset.range q, u i|) ≤ (q : ℝ) * ε' :=
        mul_le_mul_of_nonneg_left hdist.le hq_pos_r.le
      field_simp [hq_pos_r.ne'] at h1
      linarith

private lemma exists_cesaro_upper_bound {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) {M : ℝ}
    (htend : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, u k) atTop (nhds M)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∑ k ∈ Finset.range n, u k ≤ B * (n : ℝ) := by
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N₀, hN₀⟩ := htend 1 zero_lt_one
  let B : ℝ := max (|M| + 1) (∑ j ∈ Finset.range N₀, ∑ k ∈ Finset.range j, u k)
  have hB_nn : 0 ≤ B := le_trans (by positivity) (le_max_left _ _)
  refine ⟨B, hB_nn, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  · by_cases hn : n < N₀
    · have h1 : ∑ k ∈ Finset.range n, u k ≤ B :=
        (Finset.single_le_sum (f := fun j ↦ ∑ k ∈ Finset.range j, u k)
          (fun j _ ↦ Finset.sum_nonneg fun k _ ↦ hu k) (Finset.mem_range.mpr hn)).trans
          (le_max_right _ _)
      have hn_ge : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_pos
      nlinarith
    · push Not at hn
      have hdist := hN₀ n hn
      rw [Real.dist_eq] at hdist
      have hn_pos_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range n, u k := Finset.sum_nonneg fun k _ ↦ hu k
      have havg_le : (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, u k ≤ B := by
        have h1 : |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, u k| ≤ |M| + 1 := by
          have := abs_sub_abs_le_abs_sub ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, u k) M
          linarith [abs_lt.mp hdist]
        rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hn_pos_r.le) hsum_nn)] at h1
        exact h1.trans (le_max_left _ _)
      have hmul := mul_le_mul_of_nonneg_left havg_le hn_pos_r.le
      field_simp [hn_pos_r.ne'] at hmul
      linarith

private lemma stochasticPeriodicEuler_sub_eq_sum {Ω : Type*} (f g : ℕ → ℝ → ℝ) (x₀ : ℝ)
    (ξ : ℕ → Ω → ℝ) (h : ℝ) (ω : Ω) (k : ℕ) :
    stochasticPeriodicEuler f g x₀ ξ h ω k - x₀ =
      h * ∑ j ∈ Finset.range k,
        (f j (stochasticPeriodicEuler f g x₀ ξ h ω j) +
          g j (stochasticPeriodicEuler f g x₀ ξ h ω j) * ξ j ω) := by
  induction k with
  | zero => simp
  | succ k ih => rw [stochasticPeriodicEuler_succ, Finset.sum_range_succ, mul_add]; linarith

private lemma pathwise_stochastic_tracking
    {f g : ℕ → ℝ → ℝ} {ξ_ω : ℕ → ℝ} {μ₀ x₀ h x_c R N Lf Lg Mf Mg Bξ C₁ ε' : ℝ} {m : ℕ}
    (hm : 0 < m) (hN : 0 ≤ N) (hLf : 0 ≤ Lf) (hLg : 0 ≤ Lg)
    (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg) (hh : 0 < h) (hBξ : 0 ≤ Bξ) (hC₁ : 0 ≤ C₁) (hε' : 0 ≤ ε')
    (hg_per : ∀ k x, g (k + m) x = g k x)
    (hf_lip : ∀ k, ∀ x ∈ Set.Icc (x_c - R) (x_c + R), ∀ y ∈ Set.Icc (x_c - R) (x_c + R),
      |f k x - f k y| ≤ Lf * |x - y|)
    (hg_lip : ∀ k, ∀ x ∈ Set.Icc (x_c - R) (x_c + R), ∀ y ∈ Set.Icc (x_c - R) (x_c + R),
      |g k x - g k y| ≤ Lg * |x - y|)
    (hf_bound : ∀ k, ∀ x ∈ Set.Icc (x_c - R) (x_c + R), |f k x| ≤ Mf)
    (hg_bound : ∀ k, ∀ x ∈ Set.Icc (x_c - R) (x_c + R), |g k x| ≤ Mg)
    (hξ_abs : ∀ n : ℕ, ∑ j ∈ Finset.range n, |ξ_ω j| ≤ Bξ * (n : ℝ))
    (hξ_res : ∀ r < m, ∀ n : ℕ,
      |∑ j ∈ Finset.range n, (if j % m = r then ξ_ω j - μ₀ else 0)| ≤
        C₁ + ε' * ((n : ℝ) / m + 1))
    {k : ℕ} (hk : k ≤ Nat.floor (N / h))
    (hx_det : ∀ j ≤ k, deterministicPeriodicEuler f g μ₀ x₀ h j ∈ Set.Icc (x_c - R) (x_c + R))
    (hx_sto : ∀ j < k,
      stochasticPeriodicEuler f g x₀ (fun i (_ : Unit) ↦ ξ_ω i) h () j ∈
        Set.Icc (x_c - R) (x_c + R)) :
    |stochasticPeriodicEuler f g x₀ (fun i (_ : Unit) ↦ ξ_ω i) h () k -
        deterministicPeriodicEuler f g μ₀ x₀ h k| ≤
      (1 + N * (Lf + Lg * Bξ) * Real.exp (N * (Lf + Lg * Bξ))) *
        ((m : ℝ) * (h * (C₁ + ε') + N * (ε' / m)) * (Mg + N * Lg * (Mf + |μ₀| * Mg))) := by
  let MF : ℝ := Mf + |μ₀| * Mg
  let Λ : ℝ := N * (Lf + Lg * Bξ)
  let Δ : ℝ := (m : ℝ) * (h * (C₁ + ε') + N * (ε' / m)) * (Mg + N * Lg * MF)
  have : 0 ≤ MF := add_nonneg hMf (mul_nonneg (abs_nonneg μ₀) hMg)
  have : 0 ≤ Λ := by positivity
  have hΔ : 0 ≤ Δ := by positivity
  let xsto : ℕ → ℝ := stochasticPeriodicEuler f g x₀ (fun i (_ : Unit) ↦ ξ_ω i) h ()
  let xdet : ℕ → ℝ := deterministicPeriodicEuler f g μ₀ x₀ h
  let d : ℕ → ℝ := fun j ↦ |xsto j - xdet j|
  let w : ℕ → ℝ := fun j ↦ Lf + Lg * |ξ_ω j|
  have hkh_le : (k : ℝ) * h ≤ N :=
    (le_div_iff₀ hh).mp ((Nat.cast_le.mpr hk).trans (Nat.floor_le (div_nonneg hN hh.le)))
  have hw_sum : h * ∑ j ∈ Finset.range k, w j ≤ Λ := by
    calc
      h * ∑ j ∈ Finset.range k, w j
        = h * ((k : ℝ) * Lf + Lg * ∑ j ∈ Finset.range k, |ξ_ω j|) := by
          simp only [w, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, ← Finset.mul_sum]
      _ ≤ h * ((k : ℝ) * Lf + Lg * (Bξ * (k : ℝ))) := by gcongr; exact hξ_abs k
      _ = ((k : ℝ) * h) * (Lf + Lg * Bξ) := by ring
      _ ≤ Λ := mul_le_mul_of_nonneg_right hkh_le (by positivity)
  have hnoise_sum : ∀ n ≤ k,
      h * |∑ j ∈ Finset.range n, g j (xdet j) * (ξ_ω j - μ₀)| ≤ Δ := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp [hΔ]
    · have hnh_le : (n : ℝ) * h ≤ N :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hh.le).trans hkh_le
      have hsplit_r :
          ∑ j ∈ Finset.range n, g j (xdet j) * (ξ_ω j - μ₀) =
            ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range n,
              (if j % m = r then ξ_ω j - μ₀ else 0) * g r (xdet j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hper : g j (xdet j) = g (j % m) (xdet j) :=
          periodic_eq_mod (φ := fun s ↦ g s (xdet j)) (fun s ↦ hg_per s (xdet j)) j
        have hite : ∀ r ∈ Finset.range m,
            (if j % m = r then ξ_ω j - μ₀ else 0) * g r (xdet j) =
              if j % m = r then (ξ_ω j - μ₀) * g r (xdet j) else 0 := fun r _ ↦ by
          split_ifs <;> ring
        rw [Finset.sum_congr rfl hite,
          Finset.sum_ite_eq (Finset.range m) (j % m) (fun r ↦ (ξ_ω j - μ₀) * g r (xdet j))]
        simp [Finset.mem_range.mpr (Nat.mod_lt j hm), hper, mul_comm]
      calc
        h * |∑ j ∈ Finset.range n, g j (xdet j) * (ξ_ω j - μ₀)|
          ≤ ∑ r ∈ Finset.range m, h * |∑ j ∈ Finset.range n,
              (if j % m = r then ξ_ω j - μ₀ else 0) * g r (xdet j)| := by
            rw [hsplit_r, ← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hh.le
        _ ≤ ∑ _r ∈ Finset.range m, (h * (C₁ + ε') + N * (ε' / m)) * (Mg + N * Lg * MF) := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            have h1 := abs_sum_abel_lipschitz_le
              (a := fun j ↦ if j % m = r then ξ_ω j - μ₀ else 0)
              (b := fun j ↦ g r (xdet j)) (C₁ := C₁ + ε') (C₂ := ε' / m) (M_b := Mg)
              (L_b := Lg * MF) hn_pos hh.le (by positivity) (by positivity) (by positivity)
              (fun q _ ↦ by
                have hq_res := hξ_res r (Finset.mem_range.mp hr) q
                have heq : C₁ + ε' * ((q : ℝ) / m + 1) =
                    (C₁ + ε') + (ε' / m) * (q : ℝ) := by ring
                rw [heq] at hq_res; exact hq_res)
              (hg_bound r (xdet (n - 1)) (hx_det (n - 1) (by omega)))
              (fun j hj ↦ by
                have hstep : |xdet (j + 1) - xdet j| ≤ MF * h := by
                  have heq : xdet (j + 1) - xdet j =
                      h * (f j (xdet j) + μ₀ * g j (xdet j)) := by
                    simp only [xdet, deterministicPeriodicEuler_succ]; ring
                  rw [heq, abs_mul, abs_of_pos hh]
                  nlinarith [combined_bound (μ₀ := μ₀) hf_bound hg_bound j (hx_det j (by omega))]
                have hj1 : j + 1 ≤ n := by omega
                exact (hg_lip r (xdet (j + 1)) (hx_det (j + 1) (hj1.trans hn))
                  (xdet j) (hx_det j (by omega))).trans
                  ((mul_le_mul_of_nonneg_left hstep hLg).trans_eq (by ring)))
            calc
              h * |∑ j ∈ Finset.range n, _ * _|
                ≤ (h * (C₁ + ε') + (n : ℝ) * h * (ε' / m)) * (Mg + (n : ℝ) * h * (Lg * MF)) := h1
              _ ≤ (h * (C₁ + ε') + N * (ε' / m)) * (Mg + N * (Lg * MF)) := by gcongr
              _ = (h * (C₁ + ε') + N * (ε' / m)) * (Mg + N * Lg * MF) := by ring
        _ = Δ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp only [Δ]; ring
  have hd_le : ∀ n ≤ k, d n ≤ h * (∑ j ∈ Finset.range n, w j * d j) + Δ := by
    intro n hn
    have hdiff : xsto n - xdet n =
        h * ∑ j ∈ Finset.range n, (f j (xsto j) - f j (xdet j)) +
        h * ∑ j ∈ Finset.range n, (g j (xsto j) - g j (xdet j)) * ξ_ω j +
        h * ∑ j ∈ Finset.range n, g j (xdet j) * (ξ_ω j - μ₀) := by
      have h1 := stochasticPeriodicEuler_sub_eq_sum f g x₀ (fun i (_ : Unit) ↦ ξ_ω i) h () n
      have h2 := deterministicPeriodicEuler_sub_eq_sum f g μ₀ x₀ h n
      have hsub : xsto n - xdet n = (xsto n - x₀) - (xdet n - x₀) := by ring
      rw [hsub, h1, h2, ← mul_sub, ← Finset.sum_sub_distrib, ← mul_add, ← mul_add,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hlip_fg :
        h * |∑ j ∈ Finset.range n, (f j (xsto j) - f j (xdet j))| +
          h * |∑ j ∈ Finset.range n, (g j (xsto j) - g j (xdet j)) * ξ_ω j| ≤
          h * (∑ j ∈ Finset.range n, w j * d j) := by
      have hf_s : |∑ j ∈ Finset.range n, (f j (xsto j) - f j (xdet j))| ≤
          ∑ j ∈ Finset.range n, Lf * d j :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ by
          have hj_lt : j < k := (Finset.mem_range.mp hj).trans_le hn
          exact hf_lip j (xsto j) (hx_sto j hj_lt) (xdet j) (hx_det j hj_lt.le))
      have hg_s : |∑ j ∈ Finset.range n, (g j (xsto j) - g j (xdet j)) * ξ_ω j| ≤
          ∑ j ∈ Finset.range n, (Lg * |ξ_ω j|) * d j :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ by
          have hj_lt : j < k := (Finset.mem_range.mp hj).trans_le hn
          rw [abs_mul]
          have := hg_lip j (xsto j) (hx_sto j hj_lt) (xdet j) (hx_det j hj_lt.le)
          nlinarith [abs_nonneg (ξ_ω j)])
      calc
        h * |∑ j ∈ Finset.range n, _| + h * |∑ j ∈ Finset.range n, _|
          ≤ h * (∑ j ∈ Finset.range n, Lf * d j) +
              h * (∑ j ∈ Finset.range n, (Lg * |ξ_ω j|) * d j) :=
            add_le_add (mul_le_mul_of_nonneg_left hf_s hh.le)
              (mul_le_mul_of_nonneg_left hg_s hh.le)
        _ = h * (∑ j ∈ Finset.range n, w j * d j) := by
            simp only [w, add_mul, Finset.sum_add_distrib, mul_add]
    dsimp only [d]; rw [hdiff]
    calc
      |_ + _| ≤ h * |∑ j ∈ Finset.range n, (f j (xsto j) - f j (xdet j))| +
            h * |∑ j ∈ Finset.range n, (g j (xsto j) - g j (xdet j)) * ξ_ω j| +
            h * |∑ j ∈ Finset.range n, g j (xdet j) * (ξ_ω j - μ₀)| := by
          have h1 := abs_add_le
            (h * ∑ j ∈ Finset.range n, (f j (xsto j) - f j (xdet j)) +
              h * ∑ j ∈ Finset.range n, (g j (xsto j) - g j (xdet j)) * ξ_ω j)
            (h * ∑ j ∈ Finset.range n, g j (xdet j) * (ξ_ω j - μ₀))
          have h2 := abs_add_le
            (h * ∑ j ∈ Finset.range n, (f j (xsto j) - f j (xdet j)))
            (h * ∑ j ∈ Finset.range n, (g j (xsto j) - g j (xdet j)) * ξ_ω j)
          simp only [abs_mul, abs_of_pos hh] at h1 h2
          linarith
      _ ≤ h * (∑ j ∈ Finset.range n, w j * d j) + Δ := add_le_add hlip_fg (hnoise_sum n hn)
  exact weighted_gronwall_bound (d := d) hh.le hΔ
    (fun j ↦ add_nonneg hLf (mul_nonneg hLg (abs_nonneg _)))
    (fun _ ↦ abs_nonneg _) hw_sum hd_le

private lemma pathwise_small_h_bound
    {f g : ℕ → ℝ → ℝ} {ξ_ω : ℕ → ℝ} {μ₀ x₀ x_c R N δ h₀ Lf Lg Mf Mg Bξ η_tol : ℝ} {m : ℕ}
    (hm : 0 < m) (hN : 0 < N) (hδ : 0 < δ) (hh₀ : 0 < h₀) (hη_tol : 0 < η_tol)
    (hLf : 0 ≤ Lf) (hLg : 0 ≤ Lg) (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg) (hBξ : 0 ≤ Bξ)
    (hf_per : ∀ k x, f (k + m) x = f k x) (hg_per : ∀ k x, g (k + m) x = g k x)
    (hf_lip : ∀ k, ∀ x ∈ Set.Icc (x_c - R) (x_c + R), ∀ y ∈ Set.Icc (x_c - R) (x_c + R),
      |f k x - f k y| ≤ Lf * |x - y|)
    (hg_lip : ∀ k, ∀ x ∈ Set.Icc (x_c - R) (x_c + R), ∀ y ∈ Set.Icc (x_c - R) (x_c + R),
      |g k x - g k y| ≤ Lg * |x - y|)
    (hf_bound : ∀ k, ∀ x ∈ Set.Icc (x_c - R) (x_c + R), |f k x| ≤ Mf)
    (hg_bound : ∀ k, ∀ x ∈ Set.Icc (x_c - R) (x_c + R), |g k x| ≤ Mg)
    (hx_avg : ∀ h ∈ Set.Ioc 0 h₀, ∀ k ≤ Nat.floor (N / h),
      stochasticAveragedEuler f g μ₀ m x₀ h k ∈ Set.Icc (x_c - R + δ) (x_c + R - δ))
    (hξ_abs : ∀ n : ℕ, ∑ j ∈ Finset.range n, |ξ_ω j| ≤ Bξ * (n : ℝ))
    (h_res_lin : ∀ ε' : ℝ, 0 < ε' →
      ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ r < m, ∀ n : ℕ,
        |∑ j ∈ Finset.range n, (if j % m = r then ξ_ω j - μ₀ else 0)| ≤
          C₁ + ε' * ((n : ℝ) / m + 1)) :
    ∃ h_tol ∈ Set.Ioc 0 h₀, ∀ h ∈ Set.Ioc 0 h_tol,
      (∀ k ≤ Nat.floor (N / h),
        stochasticPeriodicEuler f g x₀ (fun i (_ : Unit) ↦ ξ_ω i) h () k ∈
          Set.Icc (x_c - R) (x_c + R)) ∧
      (∀ k ≤ Nat.floor (N / h),
        |stochasticPeriodicEuler f g x₀ (fun i (_ : Unit) ↦ ξ_ω i) h () k -
          stochasticAveragedEuler f g μ₀ m x₀ h k| ≤ η_tol) := by
  let MF : ℝ := Mf + |μ₀| * Mg
  let LF : ℝ := Lf + |μ₀| * Lg
  let C_det : ℝ := 2 * (m : ℝ) ^ 2 * MF * (1 + LF * N) * (1 + LF * N * Real.exp (LF * N))
  let Λ : ℝ := N * (Lf + Lg * Bξ)
  let G_amp : ℝ := 1 + Λ * Real.exp Λ
  let K_mod : ℝ := Mg + N * Lg * MF
  have hMF : 0 ≤ MF := add_nonneg hMf (mul_nonneg (abs_nonneg μ₀) hMg)
  have : 0 ≤ LF := add_nonneg hLf (mul_nonneg (abs_nonneg μ₀) hLg)
  have hC_det : 0 ≤ C_det := by positivity
  have : 0 ≤ Λ := by positivity
  have : 0 < G_amp := by positivity
  have : 0 ≤ K_mod := by positivity
  let denom_eps : ℝ := G_amp * (m : ℝ) * (N / (m : ℝ)) * K_mod + 1
  have hdenom_eps : 0 < denom_eps := by positivity
  let ε' : ℝ := (min η_tol δ / 3) / denom_eps
  have hε' : 0 < ε' := div_pos (div_pos (lt_min hη_tol hδ) (by norm_num)) hdenom_eps
  obtain ⟨C₁, hC₁, hξ_res⟩ := h_res_lin ε' hε'
  let denom_h : ℝ := G_amp * (m : ℝ) * (C₁ + ε') * K_mod + C_det + 2 * MF + 1
  have hdenom_h : 0 < denom_h := by positivity
  let h_tol : ℝ := min h₀ ((min η_tol δ / 3) / denom_h)
  have hh_tol_pos : 0 < h_tol :=
    lt_min hh₀ (div_pos (div_pos (lt_min hη_tol hδ) (by norm_num)) hdenom_h)
  refine ⟨h_tol, ⟨hh_tol_pos, min_le_left _ _⟩, fun h hh ↦ ?_⟩
  have hh_pos : 0 < h := hh.1
  have hh_le_h₀ : h ≤ h₀ := hh.2.trans (min_le_left _ _)
  have hh_prod : h * denom_h ≤ min η_tol δ / 3 :=
    (le_div_iff₀ hdenom_h).mp (hh.2.trans (min_le_right _ _))
  have hdet_small : h * (C_det + 2 * MF) ≤ min η_tol δ / 3 := by
    have h1 : C_det + 2 * MF ≤ denom_h := by
      dsimp only [denom_h]; linarith [show 0 ≤ G_amp * (m : ℝ) * (C₁ + ε') * K_mod by positivity]
    exact (mul_le_mul_of_nonneg_left h1 hh_pos.le).trans hh_prod
  have hdet_mem := deterministicPeriodicEuler_mem_Icc_of_small_h hm hN.le hδ.le hLf hLg hMf hMg
    hh_pos hf_per hg_per hf_lip hg_lip hf_bound hg_bound
    (fun k hk ↦ hx_avg h ⟨hh_pos, hh_le_h₀⟩ k hk) (by linarith [min_le_right η_tol δ])
  have hdet_track : ∀ k ≤ Nat.floor (N / h),
      |deterministicPeriodicEuler f g μ₀ x₀ h k -
        stochasticAveragedEuler f g μ₀ m x₀ h k| ≤ min η_tol δ / 3 := fun k hk ↦
    (norm_deterministicPeriodicEuler_sub_averaged_le hm hN.le hLf hLg hMf hMg hh_pos
      hf_per hg_per hf_lip hg_lip hf_bound hg_bound
      (fun j hj ↦ ⟨by linarith [(hx_avg h ⟨hh_pos, hh_le_h₀⟩ j hj).1],
        by linarith [(hx_avg h ⟨hh_pos, hh_le_h₀⟩ j hj).2]⟩)
      hdet_mem hk).trans (by nlinarith)
  have hnoise_total :
      G_amp * ((m : ℝ) * (h * (C₁ + ε') + N * (ε' / m)) * K_mod) ≤ 2 * (min η_tol δ / 3) := by
    have h1_le : G_amp * (m : ℝ) * (C₁ + ε') * K_mod ≤ denom_h := by
      dsimp only [denom_h]; linarith
    have h1 : G_amp * ((m : ℝ) * (h * (C₁ + ε')) * K_mod) ≤ min η_tol δ / 3 :=
      (mul_le_mul_of_nonneg_left h1_le hh_pos.le).trans_eq' (by ring) |>.trans hh_prod
    have h2_le : G_amp * (m : ℝ) * (N / (m : ℝ)) * K_mod ≤ denom_eps := by
      dsimp only [denom_eps]; linarith
    have h2 : G_amp * ((m : ℝ) * (N * (ε' / m)) * K_mod) ≤ min η_tol δ / 3 := by
      calc
        G_amp * ((m : ℝ) * (N * (ε' / m)) * K_mod)
          = ε' * (G_amp * (m : ℝ) * (N / (m : ℝ)) * K_mod) := by ring
        _ ≤ ε' * denom_eps := mul_le_mul_of_nonneg_left h2_le hε'.le
        _ = min η_tol δ / 3 := by dsimp only [ε']; exact div_mul_cancel₀ _ hdenom_eps.ne'
    calc
      G_amp * ((m : ℝ) * (h * (C₁ + ε') + N * (ε' / m)) * K_mod)
        = G_amp * ((m : ℝ) * (h * (C₁ + ε')) * K_mod) +
            G_amp * ((m : ℝ) * (N * (ε' / m)) * K_mod) := by ring
      _ ≤ min η_tol δ / 3 + min η_tol δ / 3 := add_le_add h1 h2
      _ = 2 * (min η_tol δ / 3) := by ring
  have hboth : ∀ k ≤ Nat.floor (N / h),
      stochasticPeriodicEuler f g x₀ (fun i (_ : Unit) ↦ ξ_ω i) h () k ∈
        Set.Icc (x_c - R) (x_c + R) ∧
      |stochasticPeriodicEuler f g x₀ (fun i (_ : Unit) ↦ ξ_ω i) h () k -
        stochasticAveragedEuler f g μ₀ m x₀ h k| ≤ min η_tol δ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have hsto_det := pathwise_stochastic_tracking hm hN.le hLf hLg hMf hMg hh_pos hBξ hC₁
        hε'.le hg_per hf_lip hg_lip hf_bound hg_bound hξ_abs hξ_res hk
        (fun j hj ↦ hdet_mem j (hj.trans hk))
        (fun j hj ↦ (ih j hj (hj.le.trans hk)).1)
      have herr_tot :
          |stochasticPeriodicEuler f g x₀ (fun i (_ : Unit) ↦ ξ_ω i) h () k -
            stochasticAveragedEuler f g μ₀ m x₀ h k| ≤ min η_tol δ :=
        (abs_sub_le _ (deterministicPeriodicEuler f g μ₀ x₀ h k) _).trans
          (by linarith [hsto_det.trans hnoise_total, hdet_track k hk])
      have havg_k := hx_avg h ⟨hh_pos, hh_le_h₀⟩ k hk
      have habs_k := abs_le.mp herr_tot
      have hmin_δ : min η_tol δ ≤ δ := min_le_right _ _
      exact ⟨⟨by linarith [havg_k.1, habs_k.1], by linarith [havg_k.2, habs_k.2]⟩, herr_tot⟩
  exact ⟨fun k hk ↦ (hboth k hk).1, fun k hk ↦ (hboth k hk).2.trans (min_le_left _ _)⟩

/-- Almost-sure uniform finite-horizon convergence of stochastic periodic Euler trajectories to
their period-averaged Euler trajectory under pairwise-independent identically distributed
noise. -/
theorem stochasticPeriodicEuler_ae_uniform_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : ℕ → ℝ → ℝ} {ξ : ℕ → Ω → ℝ} {x₀ x_c R N δ h₀ Lf Lg : ℝ} {m : ℕ}
    (hm : 0 < m) (hN : 0 < N) (hδ : 0 < δ) (hh₀ : 0 < h₀)
    (hR : 0 ≤ R) (hLf : 0 ≤ Lf) (hLg : 0 ≤ Lg)
    (hf_per : ∀ k x, f (k + m) x = f k x) (hg_per : ∀ k x, g (k + m) x = g k x)
    (hf_lip : ∀ k, ∀ x ∈ Set.Icc (x_c - R) (x_c + R), ∀ y ∈ Set.Icc (x_c - R) (x_c + R),
      |f k x - f k y| ≤ Lf * |x - y|)
    (hg_lip : ∀ k, ∀ x ∈ Set.Icc (x_c - R) (x_c + R), ∀ y ∈ Set.Icc (x_c - R) (x_c + R),
      |g k x - g k y| ≤ Lg * |x - y|)
    (hint : Integrable (ξ 0) μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on ξ))
    (hident : ∀ k, IdentDistrib (ξ k) (ξ 0) μ μ)
    (hx_avg : ∀ h ∈ Set.Ioc 0 h₀, ∀ k ≤ Nat.floor (N / h),
      stochasticAveragedEuler f g (∫ ω', ξ 0 ω' ∂μ) m x₀ h k ∈
        Set.Icc (x_c - R + δ) (x_c + R - δ)) :
    ∀ᵐ ω ∂μ,
      (∃ h₁ ∈ Set.Ioc 0 h₀, ∀ h ∈ Set.Ioc 0 h₁, ∀ k ≤ Nat.floor (N / h),
        stochasticPeriodicEuler f g x₀ ξ h ω k ∈ Set.Icc (x_c - R) (x_c + R)) ∧
      Tendsto
        (fun h ↦ Finset.sup' (Finset.range (Nat.floor (N / h) + 1))
          Finset.nonempty_range_add_one
          (fun k ↦ |stochasticPeriodicEuler f g x₀ ξ h ω k -
            stochasticAveragedEuler f g (∫ ω', ξ 0 ω' ∂μ) m x₀ h k|))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let μ₀ : ℝ := ∫ ω', ξ 0 ω' ∂μ
  let Mf : ℝ := (∑ r ∈ Finset.range m, |f r x_c|) + Lf * R
  let Mg : ℝ := (∑ r ∈ Finset.range m, |g r x_c|) + Lg * R
  have hMf : 0 ≤ Mf := add_nonneg (Finset.sum_nonneg fun r _ ↦ abs_nonneg _) (mul_nonneg hLf hR)
  have hMg : 0 ≤ Mg := add_nonneg (Finset.sum_nonneg fun r _ ↦ abs_nonneg _) (mul_nonneg hLg hR)
  have hf_bound : ∀ k, ∀ x ∈ Set.Icc (x_c - R) (x_c + R), |f k x| ≤ Mf := fun k _ hx ↦
    abs_le_of_periodic_lipschitz hm hR hLf hf_per hf_lip k hx
  have hg_bound : ∀ k, ∀ x ∈ Set.Icc (x_c - R) (x_c + R), |g k x| ≤ Mg := fun k _ hx ↦
    abs_le_of_periodic_lipschitz hm hR hLg hg_per hg_lip k hx
  filter_upwards [residue_slln_ae hm hint hindep hident] with ω ⟨hres_ω, habs_ω⟩
  obtain ⟨Bξ, hBξ, hξ_abs⟩ := exists_cesaro_upper_bound (fun k ↦ abs_nonneg (ξ k ω)) habs_ω
  have h_res_lin : ∀ ε' : ℝ, 0 < ε' →
      ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ r < m, ∀ n : ℕ,
        |∑ j ∈ Finset.range n, (if j % m = r then ξ j ω - μ₀ else 0)| ≤
          C₁ + ε' * ((n : ℝ) / m + 1) := by
    intro ε' hε'
    have h_each : ∀ r < m, ∃ C_r : ℝ, 0 ≤ C_r ∧ ∀ n : ℕ,
        |∑ j ∈ Finset.range n, (if j % m = r then ξ j ω - μ₀ else 0)| ≤
          C_r + ε' * ((n : ℝ) / m + 1) := by
      intro r hr_lt
      have htend_r : Tendsto
          (fun q : ℕ ↦ (q : ℝ)⁻¹ * ∑ i ∈ Finset.range q, (ξ (i * m + r) ω - μ₀))
          atTop (nhds 0) := by
        have hconst : Tendsto (fun q : ℕ ↦ (q : ℝ)⁻¹ * ∑ _i ∈ Finset.range q, μ₀)
            atTop (nhds μ₀) :=
          (tendsto_congr' (by
            filter_upwards [Filter.eventually_ge_atTop 1] with q hq
            have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp [hq_pos.ne'])).mpr tendsto_const_nhds
        have hsub := (hres_ω r hr_lt).sub hconst
        rw [sub_self] at hsub
        exact hsub.congr fun q ↦ by simp [Finset.sum_sub_distrib, mul_sub]
      obtain ⟨C_r, hC_r, hbound_r⟩ := exists_linear_bound_of_cesaro_tendsto htend_r hε'
      refine ⟨C_r, hC_r, fun n ↦ ?_⟩
      rw [sum_range_residue_eq_sum_quot hm hr_lt]
      have hq_le : (((n + (m - 1 - r)) / m : ℕ) : ℝ) ≤ (n : ℝ) / m + 1 := by
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
        rw [div_add_one hm_pos.ne', le_div_iff₀ hm_pos]
        have hnat : ((n + (m - 1 - r)) / m) * m ≤ n + m := by
          have := Nat.div_mul_le_self (n + (m - 1 - r)) m; omega
        exact_mod_cast hnat
      exact (hbound_r _).trans (by gcongr)
    let C_r : ℕ → ℝ := fun r ↦ if hr : r < m then Classical.choose (h_each r hr) else 0
    have hC_r_nn : ∀ r ∈ Finset.range m, 0 ≤ C_r r := fun r hr ↦ by
      have hr' : r < m := Finset.mem_range.mp hr
      dsimp only [C_r]; split_ifs
      exact (Classical.choose_spec (h_each r hr')).1
    let C₁ : ℝ := ∑ r ∈ Finset.range m, C_r r
    refine ⟨C₁, Finset.sum_nonneg hC_r_nn, fun r hr_lt n ↦ ?_⟩
    have hspec := (Classical.choose_spec (h_each r hr_lt)).2 n
    have hC_le : C_r r ≤ C₁ := Finset.single_le_sum hC_r_nn (Finset.mem_range.mpr hr_lt)
    have hCr_eq : C_r r = Classical.choose (h_each r hr_lt) := by dsimp only [C_r]; split_ifs; rfl
    linarith
  have heval_eq : ∀ h j,
      stochasticPeriodicEuler f g x₀ ξ h ω j =
        stochasticPeriodicEuler f g x₀ (fun i (_ : Unit) ↦ ξ i ω) h () j := by
    intro h j
    induction j with | zero => rfl | succ j ih => simp [stochasticPeriodicEuler_succ, ih]
  obtain ⟨h₁, hh₁, h_in_box⟩ := pathwise_small_h_bound hm hN hδ hh₀ hδ hLf hLg hMf hMg hBξ
    hf_per hg_per hf_lip hg_lip hf_bound hg_bound hx_avg hξ_abs h_res_lin
  refine ⟨⟨h₁, hh₁, fun h hh k hk ↦ by rw [heval_eq]; exact (h_in_box h hh).1 k hk⟩, ?_⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨h₂, hh₂, h_close⟩ := pathwise_small_h_bound hm hN hδ hh₀ (by positivity : 0 < ε / 2)
    hLf hLg hMf hMg hBξ hf_per hg_per hf_lip hg_lip hf_bound hg_bound hx_avg hξ_abs h_res_lin
  refine ⟨h₂, hh₂.1, fun {h} hh_pos hh_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos] at hh_dist
  have hh_mem : h ∈ Set.Ioc 0 h₂ := ⟨hh_pos, hh_dist.le⟩
  have hsup_nn :
      0 ≤ Finset.sup' (Finset.range (Nat.floor (N / h) + 1)) Finset.nonempty_range_add_one
        (fun k ↦ |stochasticPeriodicEuler f g x₀ ξ h ω k -
          stochasticAveragedEuler f g μ₀ m x₀ h k|) :=
    (abs_nonneg _).trans
      (Finset.le_sup' (f := fun k ↦ |stochasticPeriodicEuler f g x₀ ξ h ω k -
        stochasticAveragedEuler f g μ₀ m x₀ h k|)
        (Finset.mem_range.mpr (Nat.zero_lt_succ _)))
  have hsup_lt :
      Finset.sup' (Finset.range (Nat.floor (N / h) + 1)) Finset.nonempty_range_add_one
        (fun k ↦ |stochasticPeriodicEuler f g x₀ ξ h ω k -
          stochasticAveragedEuler f g μ₀ m x₀ h k|) < ε :=
    (Finset.sup'_lt_iff _).mpr fun k hk ↦ by
      rw [heval_eq]
      exact ((h_close h hh_mem).2 k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).trans_lt
        (by linarith)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]
  exact hsup_lt

private lemma measurable_stochasticPeriodicEuler
    {Ω : Type*} [MeasurableSpace Ω] {f g : ℕ → ℝ → ℝ} {ξ : ℕ → Ω → ℝ}
    (hf_meas : ∀ k, Measurable (f k)) (hg_meas : ∀ k, Measurable (g k))
    (hξ_meas : ∀ k, Measurable (ξ k)) (x₀ h : ℝ) (k : ℕ) :
    Measurable (fun ω ↦ stochasticPeriodicEuler f g x₀ ξ h ω k) := by
  induction k with
  | zero => simp [stochasticPeriodicEuler_zero]
  | succ k ih =>
    simp only [stochasticPeriodicEuler_succ]
    exact ih.add (measurable_const.mul
      (((hf_meas k).comp ih).add (((hg_meas k).comp ih).mul (hξ_meas k))))

private lemma measurable_finset_sup' {Ω : Type*} [MeasurableSpace Ω] {s : Finset ℕ}
    (hs : s.Nonempty) {φ : ℕ → Ω → ℝ} (hφ : ∀ k ∈ s, Measurable (φ k)) :
    Measurable (fun ω ↦ s.sup' hs (fun k ↦ φ k ω)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hφ a (Finset.mem_singleton_self a)
  | cons a s' ha hs' ih =>
    have hstep :
        (fun ω ↦ (Finset.cons a s' ha).sup' (Finset.cons_nonempty ha) (fun k ↦ φ k ω)) =
          fun ω ↦ max (φ a ω) (s'.sup' hs' (fun k ↦ φ k ω)) := by
      ext ω; exact Finset.sup'_cons hs' (f := fun k ↦ φ k ω)
    rw [hstep]
    exact (hφ a (Finset.mem_cons_self a s')).sup
      (ih fun k hk ↦ hφ k (Finset.mem_cons_of_mem hk))

/-- Convergence in probability of stochastic periodic Euler trajectories to their period-averaged
Euler trajectory on finite time horizons $[0, \lfloor N / h \rfloor]$ as $h \to 0^+$. -/
theorem stochasticPeriodicEuler_tendsto_measure
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g : ℕ → ℝ → ℝ} {ξ : ℕ → Ω → ℝ} {x₀ x_c R N δ h₀ Lf Lg : ℝ} {m : ℕ}
    (hm : 0 < m) (hN : 0 < N) (hδ : 0 < δ) (hh₀ : 0 < h₀)
    (hR : 0 ≤ R) (hLf : 0 ≤ Lf) (hLg : 0 ≤ Lg)
    (hf_per : ∀ k x, f (k + m) x = f k x) (hg_per : ∀ k x, g (k + m) x = g k x)
    (hf_lip : ∀ k, ∀ x ∈ Set.Icc (x_c - R) (x_c + R), ∀ y ∈ Set.Icc (x_c - R) (x_c + R),
      |f k x - f k y| ≤ Lf * |x - y|)
    (hg_lip : ∀ k, ∀ x ∈ Set.Icc (x_c - R) (x_c + R), ∀ y ∈ Set.Icc (x_c - R) (x_c + R),
      |g k x - g k y| ≤ Lg * |x - y|)
    (hf_meas : ∀ k, Measurable (f k)) (hg_meas : ∀ k, Measurable (g k))
    (hξ_meas : ∀ k, Measurable (ξ k))
    (hint : Integrable (ξ 0) μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on ξ))
    (hident : ∀ k, IdentDistrib (ξ k) (ξ 0) μ μ)
    (hx_avg : ∀ h ∈ Set.Ioc 0 h₀, ∀ k ≤ Nat.floor (N / h),
      stochasticAveragedEuler f g (∫ ω', ξ 0 ω' ∂μ) m x₀ h k ∈
        Set.Icc (x_c - R + δ) (x_c + R - δ))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun h ↦ μ {ω | ε < Finset.sup' (Finset.range (Nat.floor (N / h) + 1))
        Finset.nonempty_range_add_one
        (fun k ↦ |stochasticPeriodicEuler f g x₀ ξ h ω k -
          stochasticAveragedEuler f g (∫ ω', ξ 0 ω' ∂μ) m x₀ h k|)})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let μ₀ : ℝ := ∫ ω', ξ 0 ω' ∂μ
  let supErr : ℝ → Ω → ℝ := fun h ω ↦
    Finset.sup' (Finset.range (Nat.floor (N / h) + 1)) Finset.nonempty_range_add_one
      (fun k ↦ |stochasticPeriodicEuler f g x₀ ξ h ω k -
        stochasticAveragedEuler f g μ₀ m x₀ h k|)
  have hsup_meas : ∀ h : ℝ, Measurable (supErr h) := fun h ↦
    measurable_finset_sup' Finset.nonempty_range_add_one fun k _ ↦
      ((measurable_stochasticPeriodicEuler hf_meas hg_meas hξ_meas x₀ h k).sub
        measurable_const).norm
  have hae := stochasticPeriodicEuler_ae_uniform_tendsto hm hN hδ hh₀ hR hLf hLg
    hf_per hg_per hf_lip hg_lip hint hindep hident hx_avg
  refine Filter.tendsto_of_seq_tendsto fun u hu ↦ ?_
  let E : ℕ → Set Ω := fun n ↦ {ω | ε < supErr (u n) ω}
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦
    measurableSet_lt measurable_const (hsup_meas (u n))
  let F : ℕ → Ω → ℝ := fun n ↦ (E n).indicator (fun _ ↦ (1 : ℝ))
  have hF_tendsto : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ F n ω) atTop (nhds 0) := by
    filter_upwards [hae] with ω ⟨_, hω_tendsto⟩
    have hev_lt : ∀ᶠ n in atTop, supErr (u n) ω < ε :=
      (Metric.tendsto_nhds.mp (hω_tendsto.comp hu) ε hε).mono fun n hn ↦ by
        rw [Real.dist_eq, sub_zero] at hn
        exact (le_abs_self _).trans_lt hn
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev_lt] with n hn
    dsimp only [F]
    rw [Set.indicator_of_notMem (not_lt.mpr hn.le)]
  have hint_tendsto := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ (measurable_const.indicator (hE_meas n)).aestronglyMeasurable)
    (integrable_const (1 : ℝ))
    (fun n ↦ Eventually.of_forall fun ω ↦ by
      by_cases hω : ω ∈ E n
      · rw [Set.indicator_of_mem hω]; simp
      · rw [Set.indicator_of_notMem hω]; simp)
    hF_tendsto
  simp only [integral_zero] at hint_tendsto
  have htoReal : Tendsto (fun n ↦ (μ (E n)).toReal) atTop (nhds 0) := by
    refine hint_tendsto.congr fun n ↦ ?_
    simp [integral_indicator_const, hE_meas n, Measure.real_def]
  have hofReal := ENNReal.tendsto_ofReal htoReal
  simp only [ENNReal.ofReal_zero] at hofReal
  exact hofReal.congr fun n ↦ ENNReal.ofReal_toReal (measure_ne_top μ (E n))

end StochasticAveragingConvergence

end PaperLib.Dynamics
