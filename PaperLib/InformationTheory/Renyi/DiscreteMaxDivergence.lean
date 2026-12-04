/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.Shannon

/-!
# Discrete Max-Divergence, Pushforward Weights, and Discrete Log-Sum Inequality

Discrete max-divergence $D_\infty(p \Vert q) = \max_{x \in X} \log(p(x) / q(x))$ on finite
nonempty alphabets, pushforward weight functions along maps $\varphi : X \to Y$, data-processing
contraction of discrete max-divergence under surjections, the discrete log-sum inequality with its
proportionality equality criterion, and data-processing contraction with equality characterization
for discrete Kullback–Leibler divergence. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `InformationTheory.discreteMaxDiv`: discrete max-divergence
  $D_\infty(p \Vert q) = \max_{x \in X} \log(p(x) / q(x))$ on finite nonempty types.
* `InformationTheory.pushforwardWeight`: pushforward weight function
  $(\varphi_* p)(y) = \sum_{\varphi(x) = y} p(x)$ along a map $\varphi : X \to Y$.

## Main results

* `InformationTheory.discreteMaxDiv_def`, `InformationTheory.le_discreteMaxDiv`,
  `InformationTheory.discreteMaxDiv_le_iff`, `InformationTheory.exists_eq_discreteMaxDiv`,
  `InformationTheory.discreteMaxDiv_self`, `InformationTheory.discreteMaxDiv_nonneg`,
  `InformationTheory.discreteMaxDiv_eq_zero_iff`: order characterizations, diagonal vanishing,
  nonnegativity, and positive definiteness of discrete max-divergence.
* `InformationTheory.pushforwardWeight_def`, `InformationTheory.pushforwardWeight_nonneg`,
  `InformationTheory.pushforwardWeight_pos`, `InformationTheory.sum_pushforwardWeight`,
  `InformationTheory.discreteMaxDiv_pushforwardWeight_le`: positivity, mass preservation, and
  data-processing contraction for discrete max-divergence along surjections.
* `InformationTheory.discrete_log_sum_ineq`, `InformationTheory.discrete_log_sum_eq_iff`,
  `InformationTheory.discreteKLDiv_pushforwardWeight_le`,
  `InformationTheory.discreteKLDiv_pushforwardWeight_eq_iff`: discrete log-sum inequality with
  proportionality equality criterion, and data-processing contraction with fiberwise
  proportionality equality characterization for `InformationTheory.discreteKLDiv`.

## References

* Thomas M. Cover and Joy A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006, ISBN 978-0-471-24195-9, doi:10.1002/047174882x.
* Tim van Erven and Peter Harremoës, "Rényi Divergence and Kullback-Leibler Divergence",
  *IEEE Transactions on Information Theory*, vol. 60, no. 7, 2014, pp. 3797–3820,
  doi:10.1109/tit.2014.2320500, arXiv:1206.2459.

## Tags

max-divergence, Rényi divergence, log-sum inequality, Kullback-Leibler divergence, data processing
-/

public section

noncomputable section

open scoped BigOperators

namespace InformationTheory

/-! ### Discrete Max-Divergence -/

section DiscreteMaxDiv

variable {X : Type*}

/-- The discrete max-divergence $D_\infty(p \Vert q) = \max_{x \in X} \log(p(x) / q(x))$ between
real-valued weight functions on a finite nonempty type `X`. -/
def discreteMaxDiv [Fintype X] [Nonempty X] (p q : X → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x ↦ Real.log (p x / q x))

/-- Definitional unfolding of `discreteMaxDiv`. -/
theorem discreteMaxDiv_def [Fintype X] [Nonempty X] (p q : X → ℝ) :
    discreteMaxDiv p q =
      Finset.univ.sup' Finset.univ_nonempty (fun x ↦ Real.log (p x / q x)) := by rfl

/-- Each pointwise log-ratio $\log(p(x) / q(x))$ is bounded above by `discreteMaxDiv p q`. -/
theorem le_discreteMaxDiv [Fintype X] [Nonempty X] (p q : X → ℝ) (x : X) :
    Real.log (p x / q x) ≤ discreteMaxDiv p q :=
  Finset.le_sup' (fun x ↦ Real.log (p x / q x)) (Finset.mem_univ x)

/-- Upper-bound characterization of `discreteMaxDiv p q`. -/
theorem discreteMaxDiv_le_iff [Fintype X] [Nonempty X] (p q : X → ℝ) (c : ℝ) :
    discreteMaxDiv p q ≤ c ↔ ∀ x, Real.log (p x / q x) ≤ c := by
  rw [discreteMaxDiv_def, Finset.sup'_le_iff]
  exact ⟨fun h x ↦ h x (Finset.mem_univ x), fun h x _ ↦ h x⟩

/-- The maximum in `discreteMaxDiv p q` is attained at some element `x : X`. -/
theorem exists_eq_discreteMaxDiv [Fintype X] [Nonempty X] (p q : X → ℝ) :
    ∃ x : X, Real.log (p x / q x) = discreteMaxDiv p q := by
  obtain ⟨x, _, hx⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun x ↦ Real.log (p x / q x))
  exact ⟨x, hx.symm⟩

/-- For a nowhere-vanishing weight function `q`, `discreteMaxDiv q q = 0`. -/
@[simp, grind =]
theorem discreteMaxDiv_self [Fintype X] [Nonempty X] {q : X → ℝ} (hq : ∀ x, q x ≠ 0) :
    discreteMaxDiv q q = 0 := by
  rw [discreteMaxDiv_def]
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]
    intro x _
    simp [div_self (hq x)]
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    calc
      (0 : ℝ) = Real.log (q x₀ / q x₀) := by simp [div_self (hq x₀)]
      _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun x ↦ Real.log (q x / q x)) :=
        Finset.le_sup' (fun x ↦ Real.log (q x / q x)) (Finset.mem_univ x₀)

private lemma lt_of_nonneg_of_pos_of_log_div_lt {u v c : ℝ} (hu : 0 ≤ u) (hv : 0 < v)
    (hc : c ≤ 0) (hlog : Real.log (u / v) < c) : u < v := by
  rcases eq_or_lt_of_le hu with rfl | _
  · exact hv
  · have hlt_zero : Real.log (u / v) < 0 := lt_of_lt_of_le hlog hc
    have hdiv_lt : u / v < 1 := by
      by_contra hge
      push Not at hge
      exact not_lt_of_ge (Real.log_nonneg hge) hlt_zero
    exact (div_lt_one hv).mp hdiv_lt

private lemma le_of_nonneg_of_pos_of_log_div_nonpos {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v)
    (hlog : Real.log (u / v) ≤ 0) : u ≤ v := by
  rcases eq_or_lt_of_le hu with rfl | _
  · exact hv.le
  · have hdiv_le : u / v ≤ 1 := by
      by_contra hgt
      push Not at hgt
      exact not_le_of_gt (Real.log_pos hgt) hlog
    exact (div_le_one hv).mp hdiv_le

/-- Nonnegativity of discrete max-divergence whenever `∑ x, q x ≤ ∑ x, p x` and `q > 0`. -/
theorem discreteMaxDiv_nonneg [Fintype X] [Nonempty X] {p q : X → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x) (hsum : ∑ x, q x ≤ ∑ x, p x) :
    0 ≤ discreteMaxDiv p q := by
  by_contra hlt
  push Not at hlt
  have hpt : ∀ x : X, p x < q x := fun x ↦
    lt_of_nonneg_of_pos_of_log_div_lt (hp x) (hq x) le_rfl
      (lt_of_le_of_lt (le_discreteMaxDiv p q x) hlt)
  have hsum_lt : ∑ x : X, p x < ∑ x : X, q x :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ ↦ hpt x
  linarith

/-- Positive definiteness of discrete max-divergence on strictly positive probability weights:
`discreteMaxDiv p q = 0 ↔ p = q`. -/
theorem discreteMaxDiv_eq_zero_iff [Fintype X] [Nonempty X] {p q : X → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x) (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1) :
    discreteMaxDiv p q = 0 ↔ p = q := by
  refine ⟨fun hzero ↦ ?_, fun heq ↦ ?_⟩
  · have hle : ∀ x : X, p x ≤ q x := fun x ↦
      le_of_nonneg_of_pos_of_log_div_nonpos (hp x) (hq x)
        (hzero ▸ le_discreteMaxDiv p q x)
    have heq_all : ∀ x ∈ (Finset.univ : Finset X), p x = q x :=
      (Finset.sum_eq_sum_iff_of_le fun x _ ↦ hle x).mp (hp1.trans hq1.symm)
    exact funext fun x ↦ heq_all x (Finset.mem_univ x)
  · subst heq
    exact discreteMaxDiv_self fun x ↦ (hq x).ne'

end DiscreteMaxDiv

/-! ### Pushforward Weights and Data Processing for Max-Divergence -/

section PushforwardAndMaxDPI

variable {X Y : Type*}

/-- The pushforward weight function $(\varphi_* p)(y) = \sum_{x : \varphi(x) = y} p(x)$ along a
map $\varphi : X \to Y$. -/
def pushforwardWeight [Fintype X] (φ : X → Y) (p : X → ℝ) (y : Y) : ℝ :=
  by classical exact ∑ x with φ x = y, p x

/-- Definitional unfolding of `pushforwardWeight`. -/
theorem pushforwardWeight_def [Fintype X] (φ : X → Y) (p : X → ℝ) (y : Y) :
    pushforwardWeight φ p y = by classical exact ∑ x with φ x = y, p x := by rfl

/-- Pushforward preserves pointwise nonnegativity. -/
theorem pushforwardWeight_nonneg [Fintype X] (φ : X → Y) {p : X → ℝ}
    (hp : ∀ x, 0 ≤ p x) (y : Y) :
    0 ≤ pushforwardWeight φ p y := by
  classical
  rw [pushforwardWeight_def]
  exact Finset.sum_nonneg fun x _ ↦ hp x

/-- Pushforward of a strictly positive weight function is strictly positive on every nonempty
fiber. -/
theorem pushforwardWeight_pos [Fintype X] (φ : X → Y) {p : X → ℝ}
    (hp : ∀ x, 0 < p x) {y : Y} (hy : ∃ x, φ x = y) :
    0 < pushforwardWeight φ p y := by
  classical
  rw [pushforwardWeight_def]
  obtain ⟨x₀, hx₀⟩ := hy
  refine Finset.sum_pos (fun x _ ↦ hp x) ⟨x₀, ?_⟩
  simp [hx₀]

/-- Pushforward preserves total weight: $\sum_{y \in Y} (\varphi_* p)(y) = \sum_{x \in X} p(x)$. -/
theorem sum_pushforwardWeight [Fintype X] [Fintype Y] (φ : X → Y) (p : X → ℝ) :
    ∑ y : Y, pushforwardWeight φ p y = ∑ x : X, p x := by
  classical
  simp_rw [pushforwardWeight_def]
  exact Finset.sum_fiberwise Finset.univ φ p

/-- **Data-processing inequality for discrete max-divergence**: pushing forward along any
surjective map $\varphi : X \to Y$ cannot increase discrete max-divergence. -/
theorem discreteMaxDiv_pushforwardWeight_le [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {φ : X → Y} (hφ : Function.Surjective φ) {p q : X → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x) :
    discreteMaxDiv (pushforwardWeight φ p) (pushforwardWeight φ q) ≤ discreteMaxDiv p q := by
  classical
  set M := discreteMaxDiv p q
  have hpoint : ∀ x : X, p x ≤ Real.exp M * q x := by
    intro x
    rcases eq_or_lt_of_le (hp x) with hpx0 | hpx_pos
    · rw [← hpx0]
      exact mul_nonneg (Real.exp_pos M).le (hq x).le
    · have hlog : Real.log (p x / q x) ≤ M := le_discreteMaxDiv p q x
      have hdiv : p x / q x ≤ Real.exp M :=
        (Real.log_le_iff_le_exp (div_pos hpx_pos (hq x))).mp hlog
      exact (div_le_iff₀ (hq x)).mp hdiv
  rw [discreteMaxDiv_le_iff]
  intro y
  obtain ⟨x₀, hx₀⟩ := hφ y
  have hqy_pos : 0 < pushforwardWeight φ q y := pushforwardWeight_pos φ hq ⟨x₀, hx₀⟩
  have hpy_nn : 0 ≤ pushforwardWeight φ p y := pushforwardWeight_nonneg φ hp y
  rcases eq_or_lt_of_le hpy_nn with hpy0 | hpy_pos
  · rw [← hpy0, zero_div, Real.log_zero]
    have hpx₀0 : p x₀ = 0 := by
      have hsum0 : ∑ x ∈ Finset.univ with φ x = y, p x = 0 := by
        simpa [pushforwardWeight_def] using hpy0.symm
      exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hp x).mp hsum0 x₀
        (Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩)
    calc
      (0 : ℝ) = Real.log (p x₀ / q x₀) := by simp [hpx₀0]
      _ ≤ M := le_discreteMaxDiv p q x₀
  · have hfiber_le : pushforwardWeight φ p y ≤ Real.exp M * pushforwardWeight φ q y := by
      simp_rw [pushforwardWeight_def, Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ ↦ hpoint x
    have hdiv_le : pushforwardWeight φ p y / pushforwardWeight φ q y ≤ Real.exp M :=
      (div_le_iff₀ hqy_pos).mpr hfiber_le
    exact (Real.log_le_iff_le_exp (div_pos hpy_pos hqy_pos)).mpr hdiv_le

end PushforwardAndMaxDPI

/-! ### Discrete Log-Sum Inequality and Data Processing for Discrete KL Divergence -/

section LogSumAndKLDPI

variable {X Y : Type*}

/-- **Discrete log-sum inequality**: for nonnegative weights `p, q` on a finite set `s` with
$\mathrm{supp}(p) \subseteq \mathrm{supp}(q)$,
$(\sum_{x \in s} p(x)) \log\bigl((\sum_{x \in s} p(x)) / (\sum_{x \in s} q(x))\bigr)
\le \sum_{x \in s} p(x) \log(p(x) / q(x))$. -/
theorem discrete_log_sum_ineq (s : Finset X) {p q : X → ℝ}
    (hp : ∀ x ∈ s, 0 ≤ p x) (hq : ∀ x ∈ s, 0 ≤ q x)
    (hsupp : ∀ x ∈ s, q x = 0 → p x = 0) :
    (∑ x ∈ s, p x) * Real.log ((∑ x ∈ s, p x) / (∑ x ∈ s, q x)) ≤
      ∑ x ∈ s, p x * Real.log (p x / q x) := by
  classical
  set sPos := s.filter (fun x ↦ q x ≠ 0)
  have hfilter : ∀ f : X → ℝ, (∀ x ∈ s, q x = 0 → f x = 0) →
      ∑ x ∈ s, f x = ∑ x ∈ sPos, f x := fun f hf ↦ by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun x hx ↦ by by_cases hqx : q x = 0 <;> simp [hqx, hf x hx]
  rw [hfilter p hsupp, hfilter q fun _ _ h ↦ h,
    hfilter _ fun x hx hqx ↦ by simp [hsupp x hx hqx]]
  by_cases hsPos : sPos.Nonempty
  · exact sum_mul_log_div_le hsPos
      (fun x hx ↦ hp x (Finset.mem_filter.mp hx).1)
      (fun x hx ↦ lt_of_le_of_ne (hq x (Finset.mem_filter.mp hx).1)
        (Ne.symm (Finset.mem_filter.mp hx).2))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hsPos]
    simp

/-- **Equality characterization for the discrete log-sum inequality**: for `p ≥ 0` and `q > 0` on
`s`, equality holds if and only if `p` is proportional to `q` on `s`. -/
theorem discrete_log_sum_eq_iff (s : Finset X) {p q : X → ℝ}
    (hp : ∀ x ∈ s, 0 ≤ p x) (hq : ∀ x ∈ s, 0 < q x) :
    (∑ x ∈ s, p x) * Real.log ((∑ x ∈ s, p x) / (∑ x ∈ s, q x)) =
      ∑ x ∈ s, p x * Real.log (p x / q x) ↔
    ∃ c : ℝ, ∀ x ∈ s, p x = c * q x := by
  by_cases hs : s.Nonempty
  · rw [sum_mul_log_div_eq_iff hs hp hq]
    set P := ∑ j ∈ s, p j
    set Q := ∑ j ∈ s, q j
    have hQ_pos : 0 < Q := Finset.sum_pos hq hs
    refine ⟨fun h ↦ ⟨P / Q, fun x hx ↦ ?_⟩, fun ⟨c, hc⟩ x hx ↦ ?_⟩
    · have hmul : p x * Q = q x * P := h x hx
      rw [div_mul_eq_mul_div, eq_div_iff hQ_pos.ne']
      linarith
    · have hP : P = c * Q := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl hc
      rw [hc x hx, hP]
      ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp

/-- **Data-processing inequality for discrete Kullback–Leibler divergence**: pushing forward along
any deterministic map $\varphi : X \to Y$ cannot increase `discreteKLDiv`. -/
theorem discreteKLDiv_pushforwardWeight_le [Fintype X] [Fintype Y] (φ : X → Y) {p q : X → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hsupp : ∀ x, q x = 0 → p x = 0) :
    discreteKLDiv (pushforwardWeight φ p) (pushforwardWeight φ q) ≤ discreteKLDiv p q := by
  classical
  rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum]
  calc
    ∑ y : Y, pushforwardWeight φ p y * Real.log (pushforwardWeight φ p y / pushforwardWeight φ q y)
      ≤ ∑ y : Y, ∑ x ∈ Finset.univ with φ x = y, p x * Real.log (p x / q x) := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        simp_rw [pushforwardWeight_def]
        exact discrete_log_sum_ineq (Finset.univ.filter (fun x ↦ φ x = y))
          (fun x _ ↦ hp x) (fun x _ ↦ hq x) (fun x _ ↦ hsupp x)
    _ = ∑ x : X, p x * Real.log (p x / q x) :=
        Finset.sum_fiberwise Finset.univ φ (fun x ↦ p x * Real.log (p x / q x))

/-- **Equality characterization for discrete KL data processing**: for `p ≥ 0` and `q > 0`,
`discreteKLDiv (pushforwardWeight φ p) (pushforwardWeight φ q) = discreteKLDiv p q` if and only
if `p` is proportional to `q` on every fiber $\varphi^{-1}(y)$. -/
theorem discreteKLDiv_pushforwardWeight_eq_iff [Fintype X] [Fintype Y] (φ : X → Y) {p q : X → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x) :
    discreteKLDiv (pushforwardWeight φ p) (pushforwardWeight φ q) = discreteKLDiv p q ↔
    ∀ y : Y, ∃ c : ℝ, ∀ x : X, φ x = y → p x = c * q x := by
  classical
  rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum]
  have hfib :
      ∑ x : X, p x * Real.log (p x / q x) =
        ∑ y : Y, ∑ x ∈ Finset.univ with φ x = y, p x * Real.log (p x / q x) :=
    (Finset.sum_fiberwise Finset.univ φ (fun x ↦ p x * Real.log (p x / q x))).symm
  rw [hfib]
  have hle : ∀ y ∈ (Finset.univ : Finset Y),
      pushforwardWeight φ p y * Real.log (pushforwardWeight φ p y / pushforwardWeight φ q y) ≤
        ∑ x ∈ Finset.univ with φ x = y, p x * Real.log (p x / q x) := by
    intro y _
    simp_rw [pushforwardWeight_def]
    exact discrete_log_sum_ineq (Finset.univ.filter (fun x ↦ φ x = y))
      (fun x _ ↦ hp x) (fun x _ ↦ (hq x).le) (fun x _ hqx ↦ absurd hqx (hq x).ne')
  rw [Finset.sum_eq_sum_iff_of_le hle]
  refine ⟨fun h y ↦ ?_, fun h y _ ↦ ?_⟩
  · have hy := h y (Finset.mem_univ y)
    simp_rw [pushforwardWeight_def] at hy
    obtain ⟨c, hc⟩ := (discrete_log_sum_eq_iff (Finset.univ.filter (fun x ↦ φ x = y))
      (fun x _ ↦ hp x) (fun x _ ↦ hq x)).mp hy
    exact ⟨c, fun x hxy ↦ hc x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxy⟩)⟩
  · simp_rw [pushforwardWeight_def]
    refine (discrete_log_sum_eq_iff (Finset.univ.filter (fun x ↦ φ x = y))
      (fun x _ ↦ hp x) (fun x _ ↦ hq x)).mpr ?_
    obtain ⟨c, hc⟩ := h y
    exact ⟨c, fun x hx ↦ hc x (Finset.mem_filter.mp hx).2⟩

end LogSumAndKLDPI

end InformationTheory

end
