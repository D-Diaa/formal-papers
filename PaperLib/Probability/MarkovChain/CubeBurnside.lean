module

public import PaperLib.Probability.MarkovChain.BurnsideProcess
public import PaperLib.Probability.MixingCutoff.Basic
public import Mathlib.GroupTheory.Perm.DomMulAct
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Unbounded-Discrepancy Cutoff and the Cube Burnside Markov Chain

For unbounded nonnegative Markov chain discrepancies such as the finite-state chi-square
divergence $\chi^2(\mu, \pi)$ and $\ell^2(\pi)$ norm $\sqrt{\chi^2(\mu, \pi)}$, the mixing cutoff
phenomenon requires convergence to $0$ after $(1 + \varepsilon) t_n$ steps and divergence to
$+\infty$ before $(1 - \varepsilon) t_n$ steps. When Jerrum's Burnside process is specialized to
the symmetric group $\mathfrak{S}_n$ permuting coordinates of the $k$-ary hypercube
$\mathrm{Fin}\,n \to \mathrm{Fin}\,k$, its spectral multiplicities and balanced-state $\ell^1$ and
$\ell^2$ cutoff phenomena give rise to fundamental open problems of Diaconis, Lin, and Ram.

This module develops:

* **Unbounded-discrepancy cutoff (`HasUnboundedCutoff`)**: basic API, equivalence with arbitrary
  super-critical and sub-critical step sequences for antitone nonnegative profiles, square-root
  invariance ($\chi^2$ vs. $\ell^2(\pi)$ cutoff), a bounded-profile non-cutoff obstruction, and
  concrete positive and negative witnesses (`hasUnboundedCutoff_expStep`,
  `not_exists_hasUnboundedCutoff_expDecay`).
* **Finite-state chi-square vector discrepancy (`chiSqVec`)**: nonnegativity, second-moment
  identity, Cauchy–Schwarz bound $4\,\mathrm{tvDistVec}(\mu, \pi)^2 \le \chi^2(\mu, \pi)$, and
  Markov contraction (`IsStochasticMatrix.chiSqVec_vecMul_le`,
  `IsStochasticMatrix.chiSqVec_pow_row_antitone`).
* **Symmetric-group Burnside Markov chain on $k$-ary cubes (`cubeBurnsideMatrix`,
  `cubeBurnsideStationary`)**: explicit coordinate-permutation transition formula, positivity,
  row-stochasticity, primitivity, detailed balance, stationarity, and probability-distribution
  structure of the orbit-uniform measure.
* **Canonical open conjectures and unconditional base cases**:
  - `CubeBurnsideMultiplicityAt` and `CubeBurnsideMultiplicityConjecture` (binomial eigenvalue
    multiplicity conjecture), together with the unconditional $k = 1$ theorem
    `cubeBurnsideMultiplicityAt_one`;
  - `IsTwoSymbolBalancedSeq`, `CubeBurnsideBalancedTvCutoffAt`,
    `CubeBurnsideBalancedChiSqCutoffAt`, and `CubeBurnsideBalancedCutoffConjecture`
    (balanced-state $\ell^1$ and $\ell^2$ cutoff conjecture), together with tight parameter bounds
    (`IsTwoSymbolBalancedSeq.two_le`, `IsTwoSymbolBalancedSeq.exists_mem_Ioc`) and the explicit
    inhabitation equivalence `exists_isTwoSymbolBalancedSeq_iff` via `halfSplitCubeSeq`.

Everything in this module is proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `ProbabilityTheory.HasUnboundedCutoff`, `ProbabilityTheory.hasUnboundedCutoff_of_forall_seq`,
  `ProbabilityTheory.HasUnboundedCutoff.tendsto_zero_of_ge`,
  `ProbabilityTheory.HasUnboundedCutoff.tendsto_atTop_of_le`,
  `ProbabilityTheory.hasUnboundedCutoff_iff_forall_seq`,
  `ProbabilityTheory.hasUnboundedCutoff_sqrt_iff`,
  `ProbabilityTheory.hasUnboundedCutoff_expStep`,
  `ProbabilityTheory.not_exists_hasUnboundedCutoff_expDecay`.
* `ProbabilityTheory.chiSqVec`, `ProbabilityTheory.chiSqVec_eq_sum_sq_div_sub_one`,
  `ProbabilityTheory.four_mul_tvDistVec_sq_le_chiSqVec`,
  `ProbabilityTheory.IsStochasticMatrix.chiSqVec_vecMul_le`,
  `ProbabilityTheory.IsStochasticMatrix.chiSqVec_pow_row_antitone`.
* `ProbabilityTheory.cubeBurnsideMatrix`, `ProbabilityTheory.cubeBurnsideStationary`,
  `ProbabilityTheory.cubeBurnsideMatrix_pos`,
  `ProbabilityTheory.isStochasticMatrix_cubeBurnsideMatrix`,
  `ProbabilityTheory.isPrimitive_cubeBurnsideMatrix`,
  `ProbabilityTheory.isReversibleMeasure_cubeBurnsideMatrix`,
  `ProbabilityTheory.isStationaryMeasure_cubeBurnsideMatrix`,
  `ProbabilityTheory.isProbDist_cubeBurnsideStationary`.
* `ProbabilityTheory.CubeBurnsideMultiplicityAt`,
  `ProbabilityTheory.CubeBurnsideMultiplicityConjecture`,
  `ProbabilityTheory.cubeBurnsideMultiplicityAt_one`.
* `ProbabilityTheory.IsTwoSymbolBalancedSeq`,
  `ProbabilityTheory.CubeBurnsideBalancedTvCutoffAt`,
  `ProbabilityTheory.CubeBurnsideBalancedChiSqCutoffAt`,
  `ProbabilityTheory.CubeBurnsideBalancedCutoffConjecture`,
  `ProbabilityTheory.halfSplitCubeSeq`,
  `ProbabilityTheory.isTwoSymbolBalancedSeq_halfSplitCubeSeq`,
  `ProbabilityTheory.exists_isTwoSymbolBalancedSeq_iff`.
-/

public section

open Filter Finset
open scoped BigOperators Matrix Topology

namespace ProbabilityTheory

/-! ### 1. Unbounded-Discrepancy Mixing Cutoff -/

section UnboundedCutoff

/-- **Unbounded-discrepancy mixing cutoff**: a family of discrepancy profiles
$d_n : \mathbb{N} \to \mathbb{R}$ exhibits unbounded cutoff at scale $t_n \to \infty$ if
$d_n(\lfloor (1 + \varepsilon) t_n \rfloor) \to 0$ and
$d_n(\lfloor (1 - \varepsilon) t_n \rfloor) \to +\infty$ for every $\varepsilon \in (0, 1)$. -/
def HasUnboundedCutoff (d : ℕ → ℕ → ℝ) (t : ℕ → ℝ) : Prop :=
  Tendsto t atTop atTop ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 → Tendsto (fun n ↦ d n ⌊(1 + ε) * t n⌋₊) atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 → Tendsto (fun n ↦ d n ⌊(1 - ε) * t n⌋₊) atTop atTop)

/-- Unfolding formula for `ProbabilityTheory.HasUnboundedCutoff`. -/
theorem hasUnboundedCutoff_def (d : ℕ → ℕ → ℝ) (t : ℕ → ℝ) :
    HasUnboundedCutoff d t =
      (Tendsto t atTop atTop ∧
        (∀ ε : ℝ, 0 < ε → ε < 1 → Tendsto (fun n ↦ d n ⌊(1 + ε) * t n⌋₊) atTop (𝓝 0)) ∧
        (∀ ε : ℝ, 0 < ε → ε < 1 → Tendsto (fun n ↦ d n ⌊(1 - ε) * t n⌋₊) atTop atTop)) := by
  rfl

@[simp, grind =]
theorem hasUnboundedCutoff_iff {d : ℕ → ℕ → ℝ} {t : ℕ → ℝ} :
    HasUnboundedCutoff d t ↔
      Tendsto t atTop atTop ∧
        (∀ ε : ℝ, 0 < ε → ε < 1 → Tendsto (fun n ↦ d n ⌊(1 + ε) * t n⌋₊) atTop (𝓝 0)) ∧
        (∀ ε : ℝ, 0 < ε → ε < 1 → Tendsto (fun n ↦ d n ⌊(1 - ε) * t n⌋₊) atTop atTop) := by
  rfl

/-- Under `HasUnboundedCutoff d t`, the cutoff scale diverges: $t_n \to \infty$. -/
theorem HasUnboundedCutoff.tendsto_atTop {d : ℕ → ℕ → ℝ} {t : ℕ → ℝ}
    (h : HasUnboundedCutoff d t) : Tendsto t atTop atTop := h.1

/-- Under `HasUnboundedCutoff d t`, $d_n(\lfloor (1 + \varepsilon) t_n \rfloor) \to 0$ for every
$\varepsilon \in (0, 1)$. -/
theorem HasUnboundedCutoff.tendsto_upper {d : ℕ → ℕ → ℝ} {t : ℕ → ℝ}
    (h : HasUnboundedCutoff d t) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n ↦ d n ⌊(1 + ε) * t n⌋₊) atTop (𝓝 0) := h.2.1 ε hε0 hε1

/-- Under `HasUnboundedCutoff d t`, $d_n(\lfloor (1 - \varepsilon) t_n \rfloor) \to +\infty$ for
every $\varepsilon \in (0, 1)$. -/
theorem HasUnboundedCutoff.tendsto_lower {d : ℕ → ℕ → ℝ} {t : ℕ → ℝ}
    (h : HasUnboundedCutoff d t) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n ↦ d n ⌊(1 - ε) * t n⌋₊) atTop atTop := h.2.2 ε hε0 hε1

/-- Sufficient criterion for `HasUnboundedCutoff` from arbitrary super-critical and sub-critical
step sequences $\ell_n$. -/
theorem hasUnboundedCutoff_of_forall_seq {d : ℕ → ℕ → ℝ} {t : ℕ → ℝ}
    (ht : Tendsto t atTop atTop)
    (hup : ∀ ε : ℝ, 0 < ε → ∀ ℓ : ℕ → ℕ,
      (∀ᶠ n in atTop, (1 + ε) * t n ≤ (ℓ n : ℝ)) → Tendsto (fun n ↦ d n (ℓ n)) atTop (𝓝 0))
    (hlo : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ ℓ : ℕ → ℕ,
      (∀ᶠ n in atTop, (ℓ n : ℝ) ≤ (1 - ε) * t n) → Tendsto (fun n ↦ d n (ℓ n)) atTop atTop) :
    HasUnboundedCutoff d t := by
  refine ⟨ht, fun ε hε0 _ ↦ ?_, fun ε hε0 hε1 ↦ ?_⟩
  · refine hup (ε / 2) (half_pos hε0) (fun n ↦ ⌊(1 + ε) * t n⌋₊) ?_
    filter_upwards [ht.eventually (eventually_ge_atTop (2 / ε))] with n htn
    have hmul : 2 ≤ ε * t n := by
      have h1 := mul_le_mul_of_nonneg_left htn hε0.le
      rwa [mul_div_cancel₀ _ hε0.ne'] at h1
    have hlt := Nat.lt_floor_add_one ((1 + ε) * t n)
    linarith
  · refine hlo ε hε0 hε1 (fun n ↦ ⌊(1 - ε) * t n⌋₊) ?_
    filter_upwards [ht.eventually (eventually_ge_atTop 0)] with n htn
    have hnonneg : 0 ≤ (1 - ε) * t n := mul_nonneg (sub_nonneg.mpr hε1.le) htn
    exact Nat.floor_le hnonneg

/-- For antitone nonnegative profiles $d_n$, `HasUnboundedCutoff d t` implies convergence to $0$
along any step sequence eventually exceeding $(1 + \varepsilon) t_n$ with $\varepsilon > 0$. -/
theorem HasUnboundedCutoff.tendsto_zero_of_ge {d : ℕ → ℕ → ℝ} {t : ℕ → ℝ}
    (hc : HasUnboundedCutoff d t) (hd : ∀ n, Antitone (d n)) (hd_nonneg : ∀ n k, 0 ≤ d n k)
    {ε : ℝ} (hε : 0 < ε) {ℓ : ℕ → ℕ}
    (hℓ : ∀ᶠ n in atTop, (1 + ε) * t n ≤ (ℓ n : ℝ)) :
    Tendsto (fun n ↦ d n (ℓ n)) atTop (𝓝 0) := by
  set ε' : ℝ := min (ε / 2) (1 / 2)
  have hε'0 : 0 < ε' := lt_min (half_pos hε) (by norm_num)
  have hε'1 : ε' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hε'_le : ε' ≤ ε := (min_le_left _ _).trans (half_le_self hε.le)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hc.tendsto_upper hε'0 hε'1) (Eventually.of_forall fun n ↦ hd_nonneg n (ℓ n)) ?_
  filter_upwards [hc.tendsto_atTop.eventually (eventually_ge_atTop 0), hℓ] with n htn hℓn
  have hle : (1 + ε') * t n ≤ (ℓ n : ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith) htn).trans hℓn
  exact hd n (Nat.floor_le_of_le hle)

/-- For antitone profiles $d_n$, `HasUnboundedCutoff d t` implies divergence to $+\infty$ along
any step sequence eventually bounded above by $(1 - \varepsilon) t_n$ with
$\varepsilon \in (0, 1)$. -/
theorem HasUnboundedCutoff.tendsto_atTop_of_le {d : ℕ → ℕ → ℝ} {t : ℕ → ℝ}
    (hc : HasUnboundedCutoff d t) (hd : ∀ n, Antitone (d n))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {ℓ : ℕ → ℕ}
    (hℓ : ∀ᶠ n in atTop, (ℓ n : ℝ) ≤ (1 - ε) * t n) :
    Tendsto (fun n ↦ d n (ℓ n)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (hc.tendsto_lower hε0 hε1)
  filter_upwards [hℓ] with n hℓn
  exact hd n (Nat.le_floor hℓn)

/-- Arbitrary-sequence characterization of `HasUnboundedCutoff` for antitone nonnegative
profiles. -/
theorem hasUnboundedCutoff_iff_forall_seq {d : ℕ → ℕ → ℝ} {t : ℕ → ℝ}
    (hd : ∀ n, Antitone (d n)) (hd_nonneg : ∀ n k, 0 ≤ d n k) :
    HasUnboundedCutoff d t ↔
      Tendsto t atTop atTop ∧
        (∀ ε : ℝ, 0 < ε → ∀ ℓ : ℕ → ℕ,
          (∀ᶠ n in atTop, (1 + ε) * t n ≤ (ℓ n : ℝ)) →
            Tendsto (fun n ↦ d n (ℓ n)) atTop (𝓝 0)) ∧
        (∀ ε : ℝ, 0 < ε → ε < 1 → ∀ ℓ : ℕ → ℕ,
          (∀ᶠ n in atTop, (ℓ n : ℝ) ≤ (1 - ε) * t n) →
            Tendsto (fun n ↦ d n (ℓ n)) atTop atTop) :=
  ⟨fun hc ↦ ⟨hc.tendsto_atTop, fun _ hε _ hℓ ↦ hc.tendsto_zero_of_ge hd hd_nonneg hε hℓ,
    fun _ hε0 hε1 _ hℓ ↦ hc.tendsto_atTop_of_le hd hε0 hε1 hℓ⟩,
    fun ⟨ht, hup, hlo⟩ ↦ hasUnboundedCutoff_of_forall_seq ht hup hlo⟩

/-- **Square-root invariance of unbounded cutoff**: for nonnegative profiles $d_n(k) \ge 0$,
$\sqrt{d_n(k)}$ exhibits `HasUnboundedCutoff` at scale $t_n$ if and only if $d_n(k)$ does. -/
theorem hasUnboundedCutoff_sqrt_iff {d : ℕ → ℕ → ℝ} {t : ℕ → ℝ}
    (hd : ∀ n k, 0 ≤ d n k) :
    HasUnboundedCutoff (fun n k ↦ √(d n k)) t ↔ HasUnboundedCutoff d t := by
  constructor
  · intro hc
    refine ⟨hc.tendsto_atTop, fun ε hε0 hε1 ↦ ?_, fun ε hε0 hε1 ↦ ?_⟩
    · have hmul := (hc.tendsto_upper hε0 hε1).mul (hc.tendsto_upper hε0 hε1)
      rw [mul_zero] at hmul
      exact hmul.congr fun n ↦ Real.mul_self_sqrt (hd n _)
    · have hmul := (hc.tendsto_lower hε0 hε1).atTop_mul_atTop₀ (hc.tendsto_lower hε0 hε1)
      exact hmul.congr fun n ↦ Real.mul_self_sqrt (hd n _)
  · intro hc
    refine ⟨hc.tendsto_atTop, fun ε hε0 hε1 ↦ ?_, fun ε hε0 hε1 ↦ ?_⟩
    · simpa only [Real.sqrt_zero, Function.comp_def] using
        (Real.continuous_sqrt.tendsto 0).comp (hc.tendsto_upper hε0 hε1)
    · refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_
      set M : ℝ := max b 0
      have hM0 : 0 ≤ M := le_max_right b 0
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((hc.tendsto_lower hε0 hε1).eventually (eventually_ge_atTop (M ^ 2)))
      refine ⟨N, fun n hn ↦ (le_max_left b 0).trans ?_⟩
      calc M = √(M ^ 2) := (Real.sqrt_sq hM0).symm
        _ ≤ √(d n ⌊(1 - ε) * t n⌋₊) := Real.sqrt_le_sqrt (hN n hn)

/-- Concrete positive witness: the unbounded step profile `if k < n then (n : ℝ) else 0` exhibits
`HasUnboundedCutoff` at scale $t_n = n$. -/
theorem hasUnboundedCutoff_expStep :
    HasUnboundedCutoff (fun n k ↦ if k < n then (n : ℝ) else 0) (fun n ↦ (n : ℝ)) := by
  refine ⟨tendsto_natCast_atTop_atTop, fun ε hε0 _ ↦ ?_, fun ε hε0 hε1 ↦ ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 / ε))] with
      n hn
    have hmul : 1 ≤ ε * (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hn hε0.le
      rwa [mul_one_div_cancel hε0.ne'] at h1
    have hge : n ≤ ⌊(1 + ε) * (n : ℝ)⌋₊ :=
      Nat.le_floor (by linarith : (n : ℝ) ≤ (1 + ε) * (n : ℝ))
    simp [not_lt.mpr hge]
  · refine tendsto_natCast_atTop_atTop.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hnonneg : 0 ≤ (1 - ε) * (n : ℝ) := mul_nonneg (sub_nonneg.mpr hε1.le) hn_pos.le
    have hlt_real : (⌊(1 - ε) * (n : ℝ)⌋₊ : ℝ) < (n : ℝ) :=
      (Nat.floor_le hnonneg).trans_lt (by nlinarith)
    have hlt : ⌊(1 - ε) * (n : ℝ)⌋₊ < n := by exact_mod_cast hlt_real
    simp [hlt]

/-- Concrete negative witness: the bounded exponential-decay profile
$\exp(-k / (n + 1))$ does not exhibit `HasUnboundedCutoff` at any scale $t_n$. -/
theorem not_exists_hasUnboundedCutoff_expDecay :
    ¬ ∃ t, HasUnboundedCutoff (fun n k ↦ Real.exp (-((k : ℝ) / ((n : ℝ) + 1)))) t := by
  rintro ⟨t, hc⟩
  have hlo := hc.tendsto_lower (ε := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨n, hn⟩ := (hlo.eventually (eventually_gt_atTop 1)).exists
  have hle : Real.exp (-((⌊(1 - (1 / 2 : ℝ)) * t n⌋₊ : ℝ) / ((n : ℝ) + 1))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  linarith

end UnboundedCutoff

/-! ### 2. Finite-State Chi-Square Vector Discrepancy -/

section ChiSqVec

/-- Finite-state chi-square discrepancy $\chi^2(\mu, \pi) = \sum_{x \in S} (\mu(x) - \pi(x))^2 /
\pi(x)$. -/
noncomputable def chiSqVec {S : Type*} [Fintype S] (μ π : S → ℝ) : ℝ :=
  ∑ x : S, (μ x - π x) ^ 2 / π x

/-- Unfolding formula for `ProbabilityTheory.chiSqVec`. -/
theorem chiSqVec_def {S : Type*} [Fintype S] :
    chiSqVec (S := S) = fun μ π ↦ ∑ x : S, (μ x - π x) ^ 2 / π x := by
  rfl

@[simp, grind =]
theorem chiSqVec_apply {S : Type*} [Fintype S] (μ π : S → ℝ) :
    chiSqVec μ π = ∑ x : S, (μ x - π x) ^ 2 / π x := by
  rfl

/-- `ProbabilityTheory.chiSqVec μ π` is nonnegative whenever $\pi$ is entrywise nonnegative. -/
theorem chiSqVec_nonneg {S : Type*} [Fintype S] (μ : S → ℝ) {π : S → ℝ}
    (hπ : ∀ x, 0 ≤ π x) : 0 ≤ chiSqVec μ π :=
  sum_nonneg fun x _ ↦ div_nonneg (sq_nonneg _) (hπ x)

/-- The chi-square discrepancy of any vector with itself vanishes. -/
theorem chiSqVec_self {S : Type*} [Fintype S] (π : S → ℝ) : chiSqVec π π = 0 := by
  simp [chiSqVec_apply]

/-- Second-moment expansion $\chi^2(\mu, \pi) = \sum_x \mu(x)^2 / \pi(x) - 1$ for any vector $\mu$
of total mass $1$ and strictly positive probability distribution $\pi$. -/
theorem chiSqVec_eq_sum_sq_div_sub_one {S : Type*} [Fintype S] {μ π : S → ℝ}
    (hμ : ∑ x : S, μ x = 1) (hπ_prob : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) :
    chiSqVec μ π = (∑ x : S, μ x ^ 2 / π x) - 1 := by
  rw [chiSqVec_apply]
  have hterm : ∀ x : S, (μ x - π x) ^ 2 / π x = μ x ^ 2 / π x - 2 * μ x + π x := fun x ↦ by
    have hne : π x ≠ 0 := (hπ_pos x).ne'
    field_simp [hne]
    ring
  simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, hμ, hπ_prob.sum_eq_one]
  ring

/-- **Cauchy–Schwarz total-variation vs. chi-square inequality**: for any vector $\mu : S \to
\mathbb{R}$ and strictly positive probability distribution $\pi$,
$4\,\mathrm{tvDistVec}(\mu, \pi)^2 \le \chi^2(\mu, \pi)$. -/
theorem four_mul_tvDistVec_sq_le_chiSqVec {S : Type*} [Fintype S] {μ π : S → ℝ}
    (hπ_prob : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) :
    4 * tvDistVec μ π ^ 2 ≤ chiSqVec μ π := by
  rw [tvDistVec_apply, chiSqVec_apply]
  have hrew : 4 * ((1 / 2 : ℝ) * ∑ x : S, |μ x - π x|) ^ 2 = (∑ x : S, |μ x - π x|) ^ 2 := by
    ring
  rw [hrew]
  have hsplit : ∑ x : S, |μ x - π x| =
      ∑ x : S, (|μ x - π x| / √(π x)) * √(π x) := by
    refine sum_congr rfl fun x _ ↦ ?_
    have hsqrt_ne : √(π x) ≠ 0 := (Real.sqrt_pos.mpr (hπ_pos x)).ne'
    exact (div_mul_cancel₀ _ hsqrt_ne).symm
  rw [hsplit]
  have hcs := sum_mul_sq_le_sq_mul_sq univ
    (fun x : S ↦ |μ x - π x| / √(π x)) (fun x : S ↦ √(π x))
  have h1 : ∑ x : S, (|μ x - π x| / √(π x)) ^ 2 = ∑ x : S, (μ x - π x) ^ 2 / π x := by
    refine sum_congr rfl fun x _ ↦ ?_
    rw [div_pow, sq_abs, Real.sq_sqrt (hπ_pos x).le]
  have h2 : ∑ x : S, √(π x) ^ 2 = 1 := by
    have hsq : ∑ x : S, √(π x) ^ 2 = ∑ x : S, π x :=
      sum_congr rfl fun x _ ↦ Real.sq_sqrt (hπ_pos x).le
    rw [hsq, hπ_prob.sum_eq_one]
  rw [h1, h2, mul_one] at hcs
  exact hcs

/-- **Markov contraction of chi-square discrepancy**: pushing forward along a row-stochastic matrix
$P$ with strictly positive stationary distribution $\pi$ does not increase $\chi^2(\cdot, \pi)$. -/
theorem IsStochasticMatrix.chiSqVec_vecMul_le {S : Type*} [Fintype S] {P : Matrix S S ℝ}
    {π : S → ℝ} (hP : IsStochasticMatrix P) (hπ_stat : IsStationaryMeasure P π)
    (hπ_pos : ∀ x, 0 < π x) (μ : S → ℝ) :
    chiSqVec (μ ᵥ* P) π ≤ chiSqVec μ π := by
  rw [chiSqVec_apply, chiSqVec_apply]
  have hpoint (y : S) :
      ((μ ᵥ* P) y - π y) ^ 2 / π y ≤ ∑ x : S, (μ x - π x) ^ 2 / π x * P x y := by
    have hstat_y : (π ᵥ* P) y = π y := congrFun hπ_stat y
    have hdiff : (μ ᵥ* P) y - π y = ∑ x : S, (μ x - π x) * P x y := by
      rw [← hstat_y]
      simp only [Matrix.vecMul, dotProduct, ← sum_sub_distrib, sub_mul]
    have hfac : ∑ x : S, (μ x - π x) * P x y =
        ∑ x : S, ((μ x - π x) / √(π x) * √(P x y)) * √(π x * P x y) := by
      refine sum_congr rfl fun x _ ↦ ?_
      have hsqrt_pos : 0 < √(π x) := Real.sqrt_pos.mpr (hπ_pos x)
      rw [Real.sqrt_mul (hπ_pos x).le, mul_assoc, ← mul_assoc √(P x y), mul_comm √(P x y),
        mul_assoc √(π x), Real.mul_self_sqrt (hP.1 x y), ← mul_assoc,
        div_mul_cancel₀ _ hsqrt_pos.ne']
    rw [hdiff, hfac]
    have hcs := sum_mul_sq_le_sq_mul_sq univ
      (fun x : S ↦ (μ x - π x) / √(π x) * √(P x y)) (fun x : S ↦ √(π x * P x y))
    have hA : ∑ x : S, ((μ x - π x) / √(π x) * √(P x y)) ^ 2 =
        ∑ x : S, (μ x - π x) ^ 2 / π x * P x y := by
      refine sum_congr rfl fun x _ ↦ ?_
      rw [mul_pow, div_pow, Real.sq_sqrt (hπ_pos x).le, Real.sq_sqrt (hP.1 x y)]
    have hB : ∑ x : S, √(π x * P x y) ^ 2 = π y := by
      calc ∑ x : S, √(π x * P x y) ^ 2
          = ∑ x : S, π x * P x y :=
            sum_congr rfl fun x _ ↦ Real.sq_sqrt (mul_nonneg (hπ_pos x).le (hP.1 x y))
        _ = (π ᵥ* P) y := rfl
        _ = π y := hstat_y
    rw [hA, hB] at hcs
    exact (div_le_iff₀ (hπ_pos y)).mpr hcs
  calc ∑ y : S, ((μ ᵥ* P) y - π y) ^ 2 / π y
      ≤ ∑ y : S, ∑ x : S, (μ x - π x) ^ 2 / π x * P x y := sum_le_sum fun y _ ↦ hpoint y
    _ = ∑ x : S, (μ x - π x) ^ 2 / π x * ∑ y : S, P x y := by
          rw [sum_comm]
          exact sum_congr rfl fun x _ ↦ (mul_sum _ _ _).symm
    _ = ∑ x : S, (μ x - π x) ^ 2 / π x := by
          refine sum_congr rfl fun x _ ↦ ?_
          rw [hP.2 x, mul_one]

/-- Along iterates of a row-stochastic matrix $P$ with strictly positive stationary distribution
$\pi$, the $t$-step chi-square profile $\chi^2(P^t(x, \cdot), \pi)$ is antitone in $t$. -/
theorem IsStochasticMatrix.chiSqVec_pow_row_antitone {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hπ_stat : IsStationaryMeasure P π) (hπ_pos : ∀ y, 0 < π y) (x : S) :
    Antitone (fun ℓ : ℕ ↦ chiSqVec ((P ^ ℓ) x) π) := by
  refine antitone_nat_of_succ_le fun ℓ ↦ ?_
  have hrow : (P ^ (ℓ + 1)) x = ((P ^ ℓ) x) ᵥ* P := by
    ext y
    simp [pow_succ, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  rw [hrow]
  exact hP.chiSqVec_vecMul_le hπ_stat hπ_pos ((P ^ ℓ) x)

end ChiSqVec

/-! ### 3. Symmetric-Group Burnside Markov Chain on $k$-ary Cubes -/

section CubeBurnsideChain

/-- Transition matrix of Jerrum's Burnside Markov chain for the symmetric group $\mathfrak{S}_n$
acting on the $k$-ary hypercube $\mathrm{Fin}\,n \to \mathrm{Fin}\,k$ by coordinate
permutation. -/
noncomputable def cubeBurnsideMatrix (n k : ℕ) :
    Matrix (Fin n → Fin k) (Fin n → Fin k) ℝ :=
  let _ : Fintype (Equiv.Perm (Fin n))ᵈᵐᵃ := Fintype.ofEquiv (Equiv.Perm (Fin n)) DomMulAct.mk
  burnsideMatrix (Equiv.Perm (Fin n))ᵈᵐᵃ (Fin n → Fin k)

/-- Orbit-weighted uniform stationary distribution of the $\mathfrak{S}_n$ Burnside Markov chain
on $\mathrm{Fin}\,n \to \mathrm{Fin}\,k$. -/
noncomputable def cubeBurnsideStationary (n k : ℕ) : (Fin n → Fin k) → ℝ :=
  orbitUniformDist (Equiv.Perm (Fin n))ᵈᵐᵃ (Fin n → Fin k)

/-- Identification of `ProbabilityTheory.cubeBurnsideMatrix` with `burnsideMatrix` on
`(Equiv.Perm (Fin n))ᵈᵐᵃ`. -/
theorem cubeBurnsideMatrix_def (n k : ℕ) [Fintype (Equiv.Perm (Fin n))ᵈᵐᵃ] :
    cubeBurnsideMatrix n k = burnsideMatrix (Equiv.Perm (Fin n))ᵈᵐᵃ (Fin n → Fin k) := by
  dsimp only [cubeBurnsideMatrix]
  congr!

/-- Identification of `ProbabilityTheory.cubeBurnsideStationary` with `orbitUniformDist` on
`(Equiv.Perm (Fin n))ᵈᵐᵃ`. -/
theorem cubeBurnsideStationary_def (n k : ℕ) :
    cubeBurnsideStationary n k = orbitUniformDist (Equiv.Perm (Fin n))ᵈᵐᵃ (Fin n → Fin k) := by
  rfl

private lemma domMulAct_mk_smul_eq_comp {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (z : Fin n → Fin k) : DomMulAct.mk σ • z = z ∘ σ := by
  ext i
  rfl

/-- Explicit coordinate-permutation formula for entries of
`ProbabilityTheory.cubeBurnsideMatrix`. -/
@[simp, grind =]
theorem cubeBurnsideMatrix_apply (n k : ℕ) (x y : Fin n → Fin k) :
    cubeBurnsideMatrix n k x y =
      ((univ.filter fun σ : Equiv.Perm (Fin n) ↦ x ∘ σ = x).card : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n),
          if x ∘ σ = x ∧ y ∘ σ = y then
            ((univ.filter fun z : Fin n → Fin k ↦ z ∘ σ = z).card : ℝ)⁻¹
          else 0 := by
  classical
  let _ : Fintype (Equiv.Perm (Fin n))ᵈᵐᵃ := Fintype.ofEquiv (Equiv.Perm (Fin n)) DomMulAct.mk
  rw [cubeBurnsideMatrix_def, burnsideMatrix_apply]
  have hstab_card :
      Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin n))ᵈᵐᵃ x) =
        (univ.filter fun σ : Equiv.Perm (Fin n) ↦ x ∘ σ = x).card := by
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr
      (Equiv.subtypeEquiv DomMulAct.mk.symm fun g ↦ ?_)
    obtain ⟨σ, rfl⟩ := DomMulAct.mk.surjective g
    simp [MulAction.mem_stabilizer_iff, domMulAct_mk_smul_eq_comp]
  rw [hstab_card]
  congr 1
  refine (Fintype.sum_equiv DomMulAct.mk _ _ fun σ ↦ ?_).symm
  have hmem (w : Fin n → Fin k) :
      DomMulAct.mk σ ∈ MulAction.stabilizer (Equiv.Perm (Fin n))ᵈᵐᵃ w ↔ w ∘ σ = w := by
    simp [MulAction.mem_stabilizer_iff, domMulAct_mk_smul_eq_comp]
  have hfix :
      Fintype.card (MulAction.fixedBy (Fin n → Fin k) (DomMulAct.mk σ)) =
        (univ.filter fun z : Fin n → Fin k ↦ z ∘ σ = z).card := by
    rw [Fintype.card_subtype]
    congr 1
  by_cases hxy : x ∘ σ = x ∧ y ∘ σ = y
  · have hxy' : DomMulAct.mk σ ∈ MulAction.stabilizer (Equiv.Perm (Fin n))ᵈᵐᵃ x ∧
        DomMulAct.mk σ ∈ MulAction.stabilizer (Equiv.Perm (Fin n))ᵈᵐᵃ y :=
      ⟨(hmem x).mpr hxy.1, (hmem y).mpr hxy.2⟩
    simp only [hxy, hxy', hfix]
  · have hxy' : ¬ (DomMulAct.mk σ ∈ MulAction.stabilizer (Equiv.Perm (Fin n))ᵈᵐᵃ x ∧
        DomMulAct.mk σ ∈ MulAction.stabilizer (Equiv.Perm (Fin n))ᵈᵐᵃ y) :=
      fun h ↦ hxy ⟨(hmem x).mp h.1, (hmem y).mp h.2⟩
    simp only [hxy, hxy', ↓reduceIte]

/-- Every entry of `ProbabilityTheory.cubeBurnsideMatrix` is strictly positive. -/
theorem cubeBurnsideMatrix_pos (n k : ℕ) (x y : Fin n → Fin k) :
    0 < cubeBurnsideMatrix n k x y := by
  let _ : Fintype (Equiv.Perm (Fin n))ᵈᵐᵃ := Fintype.ofEquiv (Equiv.Perm (Fin n)) DomMulAct.mk
  rw [cubeBurnsideMatrix_def]
  exact burnsideMatrix_pos (Equiv.Perm (Fin n))ᵈᵐᵃ (Fin n → Fin k) x y

/-- Every entry of `ProbabilityTheory.cubeBurnsideMatrix` is nonnegative. -/
theorem cubeBurnsideMatrix_nonneg (n k : ℕ) (x y : Fin n → Fin k) :
    0 ≤ cubeBurnsideMatrix n k x y :=
  (cubeBurnsideMatrix_pos n k x y).le

/-- `ProbabilityTheory.cubeBurnsideMatrix n k` is row-stochastic. -/
theorem isStochasticMatrix_cubeBurnsideMatrix (n k : ℕ) :
    IsStochasticMatrix (cubeBurnsideMatrix n k) := by
  let _ : Fintype (Equiv.Perm (Fin n))ᵈᵐᵃ := Fintype.ofEquiv (Equiv.Perm (Fin n)) DomMulAct.mk
  rw [cubeBurnsideMatrix_def]
  exact isStochasticMatrix_burnsideMatrix (Equiv.Perm (Fin n))ᵈᵐᵃ (Fin n → Fin k)

/-- `ProbabilityTheory.cubeBurnsideMatrix n k` is primitive. -/
theorem isPrimitive_cubeBurnsideMatrix (n k : ℕ) :
    (cubeBurnsideMatrix n k).IsPrimitive := by
  let _ : Fintype (Equiv.Perm (Fin n))ᵈᵐᵃ := Fintype.ofEquiv (Equiv.Perm (Fin n)) DomMulAct.mk
  rw [cubeBurnsideMatrix_def]
  exact isPrimitive_burnsideMatrix (Equiv.Perm (Fin n))ᵈᵐᵃ (Fin n → Fin k)

/-- `ProbabilityTheory.cubeBurnsideMatrix n k` is reversible with respect to
`ProbabilityTheory.cubeBurnsideStationary n k`. -/
theorem isReversibleMeasure_cubeBurnsideMatrix (n k : ℕ) :
    IsReversibleMeasure (cubeBurnsideMatrix n k) (cubeBurnsideStationary n k) := by
  let _ : Fintype (Equiv.Perm (Fin n))ᵈᵐᵃ := Fintype.ofEquiv (Equiv.Perm (Fin n)) DomMulAct.mk
  rw [cubeBurnsideMatrix_def, cubeBurnsideStationary_def]
  exact isReversibleMeasure_burnsideMatrix (Equiv.Perm (Fin n))ᵈᵐᵃ (Fin n → Fin k)

/-- `ProbabilityTheory.cubeBurnsideStationary n k` is stationary for
`ProbabilityTheory.cubeBurnsideMatrix n k`. -/
theorem isStationaryMeasure_cubeBurnsideMatrix (n k : ℕ) :
    IsStationaryMeasure (cubeBurnsideMatrix n k) (cubeBurnsideStationary n k) :=
  (isReversibleMeasure_cubeBurnsideMatrix n k).isStationaryMeasure
    (isStochasticMatrix_cubeBurnsideMatrix n k)

/-- Every state has strictly positive mass under
`ProbabilityTheory.cubeBurnsideStationary n k`. -/
theorem cubeBurnsideStationary_pos (n k : ℕ) (x : Fin n → Fin k) :
    0 < cubeBurnsideStationary n k x := by
  rw [cubeBurnsideStationary_def]
  exact orbitUniformDist_pos (Equiv.Perm (Fin n))ᵈᵐᵃ (Fin n → Fin k) x

/-- For $k \ge 1$ (`[NeZero k]`), `ProbabilityTheory.cubeBurnsideStationary n k` is a probability
distribution on $\mathrm{Fin}\,n \to \mathrm{Fin}\,k$. -/
theorem isProbDist_cubeBurnsideStationary (n k : ℕ) [NeZero k] :
    IsProbDist (cubeBurnsideStationary n k) := by
  have _ : Nonempty (Fin n → Fin k) := ⟨fun _ ↦ ⟨0, NeZero.pos k⟩⟩
  rw [cubeBurnsideStationary_def]
  exact isProbDist_orbitUniformDist (Equiv.Perm (Fin n))ᵈᵐᵃ (Fin n → Fin k)

/-- The $\ell$-step chi-square discrepancy profile of `cubeBurnsideMatrix n k` from any initial
vertex $x$ is antitone in $\ell$. -/
theorem chiSqVec_cubeBurnsideMatrix_pow_antitone (n k : ℕ) (x : Fin n → Fin k) :
    Antitone (fun ℓ : ℕ ↦ chiSqVec ((cubeBurnsideMatrix n k ^ ℓ) x) (cubeBurnsideStationary n k)) :=
  (isStochasticMatrix_cubeBurnsideMatrix n k).chiSqVec_pow_row_antitone
    (isStationaryMeasure_cubeBurnsideMatrix n k) (cubeBurnsideStationary_pos n k) x

end CubeBurnsideChain

/-! ### 4. Binomial Eigenvalue Multiplicity & Balanced-State Cutoff Conjectures -/

section ConjecturesAndBaseCases

/-- Binomial eigenvalue multiplicity property at alphabet size $k$: every nonzero real number $\mu$
occurring as an eigenvalue of `cubeBurnsideMatrix n₀ k` for some $n_0 \in \mathbb{N}$ has
eigenspace dimension $a \binom{n}{b}$ across all $n \in \mathbb{N}$ for positive $a \in \mathbb{N}$
and $b \in \mathbb{N}$. -/
def CubeBurnsideMultiplicityAt (k : ℕ) : Prop :=
  ∀ μ : ℝ, μ ≠ 0 →
    (∃ n₀ : ℕ, Module.End.HasEigenvalue (cubeBurnsideMatrix n₀ k).mulVecLin μ) →
    ∃ a b : ℕ, 1 ≤ a ∧ ∀ n : ℕ,
      Module.finrank ℝ (Module.End.eigenspace (cubeBurnsideMatrix n k).mulVecLin μ) =
        a * n.choose b

/-- Unfolding formula for `ProbabilityTheory.CubeBurnsideMultiplicityAt`. -/
theorem cubeBurnsideMultiplicityAt_def (k : ℕ) :
    CubeBurnsideMultiplicityAt k =
      (∀ μ : ℝ, μ ≠ 0 →
        (∃ n₀ : ℕ, Module.End.HasEigenvalue (cubeBurnsideMatrix n₀ k).mulVecLin μ) →
        ∃ a b : ℕ, 1 ≤ a ∧ ∀ n : ℕ,
          Module.finrank ℝ (Module.End.eigenspace (cubeBurnsideMatrix n k).mulVecLin μ) =
            a * n.choose b) := by
  rfl

@[simp, grind =]
theorem cubeBurnsideMultiplicityAt_iff {k : ℕ} :
    CubeBurnsideMultiplicityAt k ↔
      ∀ μ : ℝ, μ ≠ 0 →
        (∃ n₀ : ℕ, Module.End.HasEigenvalue (cubeBurnsideMatrix n₀ k).mulVecLin μ) →
        ∃ a b : ℕ, 1 ≤ a ∧ ∀ n : ℕ,
          Module.finrank ℝ (Module.End.eigenspace (cubeBurnsideMatrix n k).mulVecLin μ) =
            a * n.choose b := by
  rfl

/-- **Diaconis–Lin–Ram binomial eigenvalue multiplicity conjecture**:
`CubeBurnsideMultiplicityAt k` holds for every alphabet size $k \ge 2$. -/
def CubeBurnsideMultiplicityConjecture : Prop :=
  ∀ k : ℕ, 2 ≤ k → CubeBurnsideMultiplicityAt k

/-- Unfolding formula for `ProbabilityTheory.CubeBurnsideMultiplicityConjecture`. -/
theorem cubeBurnsideMultiplicityConjecture_def :
    CubeBurnsideMultiplicityConjecture = (∀ k : ℕ, 2 ≤ k → CubeBurnsideMultiplicityAt k) := by
  rfl

@[simp, grind =]
theorem cubeBurnsideMultiplicityConjecture_iff :
    CubeBurnsideMultiplicityConjecture ↔ ∀ k : ℕ, 2 ≤ k → CubeBurnsideMultiplicityAt k := by
  rfl

private lemma cubeBurnsideMatrix_one_mulVecLin (n : ℕ) :
    (cubeBurnsideMatrix n 1).mulVecLin = LinearMap.id := by
  refine LinearMap.ext fun v ↦ funext fun x ↦ ?_
  have hentry : cubeBurnsideMatrix n 1 x x = 1 := by
    have hrow := (isStochasticMatrix_cubeBurnsideMatrix n 1).2 x
    rw [Fintype.sum_unique] at hrow
    rwa [Subsingleton.elim default x] at hrow
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_unique,
    LinearMap.id_apply]
  rw [Subsingleton.elim default x, hentry, one_mul]

/-- Unconditional $k = 1$ base case: on the singleton state space $\mathrm{Fin}\,n \to
\mathrm{Fin}\,1$, `cubeBurnsideMatrix n 1` acts as the identity with unique eigenvalue $1$ of
multiplicity $1 = 1 \cdot \binom{n}{0}$ for every $n \in \mathbb{N}$. -/
theorem cubeBurnsideMultiplicityAt_one : CubeBurnsideMultiplicityAt 1 := by
  intro μ _ ⟨n₀, hμ⟩
  rw [cubeBurnsideMatrix_one_mulVecLin] at hμ
  rw [Module.End.hasEigenvalue_iff] at hμ
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
  rw [Module.End.mem_eigenspace_iff, LinearMap.id_apply] at hv_mem
  have hv_def : v default ≠ 0 := fun h0 ↦ hv_ne (funext fun x ↦ by
    rw [Subsingleton.elim x default, h0]; rfl)
  have hμ_eq : μ = 1 := by
    have hval : v default = μ * v default := congrFun hv_mem default
    exact mul_right_cancel₀ hv_def (by linarith)
  subst hμ_eq
  refine ⟨1, 0, le_rfl, fun n ↦ ?_⟩
  rw [cubeBurnsideMatrix_one_mulVecLin, Nat.choose_zero_right, mul_one]
  have htop : Module.End.eigenspace (LinearMap.id : ((Fin n → Fin 1) → ℝ) →ₗ[ℝ] _) 1 = ⊤ := by
    ext w
    simp
  rw [htop, finrank_top, Module.finrank_pi, Fintype.card_unique]

/-- A sequence of initial $k$-ary hypercube configurations $x_n : \mathrm{Fin}\,n \to
\mathrm{Fin}\,k$ is **two-symbol balanced** if there exists $c > 0$ such that eventually at least
two distinct symbols each appear at least $c n$ times in $x_n$. -/
def IsTwoSymbolBalancedSeq {k : ℕ} (x : ∀ n : ℕ, Fin n → Fin k) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ a b : Fin k, a ≠ b ∧
    c * (n : ℝ) ≤ ((univ.filter fun i : Fin n ↦ x n i = a).card : ℝ) ∧
    c * (n : ℝ) ≤ ((univ.filter fun i : Fin n ↦ x n i = b).card : ℝ)

/-- Unfolding formula for `ProbabilityTheory.IsTwoSymbolBalancedSeq`. -/
theorem isTwoSymbolBalancedSeq_def {k : ℕ} (x : ∀ n : ℕ, Fin n → Fin k) :
    IsTwoSymbolBalancedSeq x =
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ a b : Fin k, a ≠ b ∧
        c * (n : ℝ) ≤ ((univ.filter fun i : Fin n ↦ x n i = a).card : ℝ) ∧
        c * (n : ℝ) ≤ ((univ.filter fun i : Fin n ↦ x n i = b).card : ℝ)) := by
  rfl

@[simp, grind =]
theorem isTwoSymbolBalancedSeq_iff {k : ℕ} {x : ∀ n : ℕ, Fin n → Fin k} :
    IsTwoSymbolBalancedSeq x ↔
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ a b : Fin k, a ≠ b ∧
        c * (n : ℝ) ≤ ((univ.filter fun i : Fin n ↦ x n i = a).card : ℝ) ∧
        c * (n : ℝ) ≤ ((univ.filter fun i : Fin n ↦ x n i = b).card : ℝ) := by
  rfl

/-- Total-variation ($\ell^1$) cutoff property of the $\mathfrak{S}_n$ Burnside Markov chain on
$\mathrm{Fin}\,n \to \mathrm{Fin}\,k$ started from $(x_n)_{n \in \mathbb{N}}$. -/
def CubeBurnsideBalancedTvCutoffAt (k : ℕ) (x : ∀ n : ℕ, Fin n → Fin k) : Prop :=
  ∃ t : ℕ → ℝ, HasCutoff
    (fun n ℓ ↦ tvDistVec ((cubeBurnsideMatrix n k ^ ℓ) (x n)) (cubeBurnsideStationary n k)) t

/-- Unfolding formula for `ProbabilityTheory.CubeBurnsideBalancedTvCutoffAt`. -/
theorem cubeBurnsideBalancedTvCutoffAt_def (k : ℕ) (x : ∀ n : ℕ, Fin n → Fin k) :
    CubeBurnsideBalancedTvCutoffAt k x =
      (∃ t : ℕ → ℝ, HasCutoff
        (fun n ℓ ↦ tvDistVec ((cubeBurnsideMatrix n k ^ ℓ) (x n)) (cubeBurnsideStationary n k))
        t) := by
  rfl

@[simp, grind =]
theorem cubeBurnsideBalancedTvCutoffAt_iff {k : ℕ} {x : ∀ n : ℕ, Fin n → Fin k} :
    CubeBurnsideBalancedTvCutoffAt k x ↔
      ∃ t : ℕ → ℝ, HasCutoff
        (fun n ℓ ↦ tvDistVec ((cubeBurnsideMatrix n k ^ ℓ) (x n)) (cubeBurnsideStationary n k))
        t := by
  rfl

/-- Chi-square ($\ell^2(\pi)$) unbounded cutoff property of the $\mathfrak{S}_n$ Burnside Markov
chain on $\mathrm{Fin}\,n \to \mathrm{Fin}\,k$ started from $(x_n)_{n \in \mathbb{N}}$. -/
def CubeBurnsideBalancedChiSqCutoffAt (k : ℕ) (x : ∀ n : ℕ, Fin n → Fin k) : Prop :=
  ∃ t : ℕ → ℝ, HasUnboundedCutoff
    (fun n ℓ ↦ chiSqVec ((cubeBurnsideMatrix n k ^ ℓ) (x n)) (cubeBurnsideStationary n k)) t

/-- Unfolding formula for `ProbabilityTheory.CubeBurnsideBalancedChiSqCutoffAt`. -/
theorem cubeBurnsideBalancedChiSqCutoffAt_def (k : ℕ) (x : ∀ n : ℕ, Fin n → Fin k) :
    CubeBurnsideBalancedChiSqCutoffAt k x =
      (∃ t : ℕ → ℝ, HasUnboundedCutoff
        (fun n ℓ ↦ chiSqVec ((cubeBurnsideMatrix n k ^ ℓ) (x n)) (cubeBurnsideStationary n k))
        t) := by
  rfl

@[simp, grind =]
theorem cubeBurnsideBalancedChiSqCutoffAt_iff {k : ℕ} {x : ∀ n : ℕ, Fin n → Fin k} :
    CubeBurnsideBalancedChiSqCutoffAt k x ↔
      ∃ t : ℕ → ℝ, HasUnboundedCutoff
        (fun n ℓ ↦ chiSqVec ((cubeBurnsideMatrix n k ^ ℓ) (x n)) (cubeBurnsideStationary n k))
        t := by
  rfl

/-- **Diaconis–Lin–Ram balanced-state $\ell^1$ and $\ell^2$ cutoff conjecture**: for every alphabet
size $k \ge 2$ and every two-symbol balanced initial sequence $x_n : \mathrm{Fin}\,n \to
\mathrm{Fin}\,k$, the $\mathfrak{S}_n$ Burnside chain exhibits both total-variation cutoff and
chi-square unbounded cutoff. -/
def CubeBurnsideBalancedCutoffConjecture : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ x : (∀ n : ℕ, Fin n → Fin k),
    IsTwoSymbolBalancedSeq x →
    CubeBurnsideBalancedTvCutoffAt k x ∧ CubeBurnsideBalancedChiSqCutoffAt k x

/-- Unfolding formula for `ProbabilityTheory.CubeBurnsideBalancedCutoffConjecture`. -/
theorem cubeBurnsideBalancedCutoffConjecture_def :
    CubeBurnsideBalancedCutoffConjecture =
      (∀ k : ℕ, 2 ≤ k → ∀ x : (∀ n : ℕ, Fin n → Fin k),
        IsTwoSymbolBalancedSeq x →
        CubeBurnsideBalancedTvCutoffAt k x ∧ CubeBurnsideBalancedChiSqCutoffAt k x) := by
  rfl

@[simp, grind =]
theorem cubeBurnsideBalancedCutoffConjecture_iff :
    CubeBurnsideBalancedCutoffConjecture ↔
      ∀ k : ℕ, 2 ≤ k → ∀ x : (∀ n : ℕ, Fin n → Fin k),
        IsTwoSymbolBalancedSeq x →
        CubeBurnsideBalancedTvCutoffAt k x ∧ CubeBurnsideBalancedChiSqCutoffAt k x := by
  rfl

/-- Any two-symbol balanced sequence requires alphabet size $k \ge 2$. -/
theorem IsTwoSymbolBalancedSeq.two_le {k : ℕ} {x : ∀ n : ℕ, Fin n → Fin k}
    (hx : IsTwoSymbolBalancedSeq x) : 2 ≤ k := by
  obtain ⟨_, _, hev⟩ := hx
  obtain ⟨_, a, b, hab, _, _⟩ := hev.exists
  have hval : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
  omega

/-- Any density witness $c$ for `IsTwoSymbolBalancedSeq x` satisfies $c \in (0, 1 / 2]$. -/
theorem IsTwoSymbolBalancedSeq.exists_mem_Ioc {k : ℕ} {x : ∀ n : ℕ, Fin n → Fin k}
    (hx : IsTwoSymbolBalancedSeq x) :
    ∃ c ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ᶠ n : ℕ in atTop, ∃ a b : Fin k, a ≠ b ∧
      c * (n : ℝ) ≤ ((univ.filter fun i : Fin n ↦ x n i = a).card : ℝ) ∧
      c * (n : ℝ) ≤ ((univ.filter fun i : Fin n ↦ x n i = b).card : ℝ) := by
  obtain ⟨c, hc0, hev⟩ := hx
  obtain ⟨n, hn1, a, b, hab, ha, hb⟩ := ((eventually_ge_atTop (1 : ℕ)).and hev).exists
  have hdisj : Disjoint (univ.filter fun i : Fin n ↦ x n i = a)
      (univ.filter fun i : Fin n ↦ x n i = b) :=
    disjoint_filter.mpr fun _ _ h1 h2 ↦ hab (h1.symm.trans h2)
  have hcard : (univ.filter fun i : Fin n ↦ x n i = a).card +
      (univ.filter fun i : Fin n ↦ x n i = b).card ≤ n := by
    calc (univ.filter fun i : Fin n ↦ x n i = a).card +
          (univ.filter fun i : Fin n ↦ x n i = b).card
        = ((univ.filter fun i : Fin n ↦ x n i = a) ∪
            (univ.filter fun i : Fin n ↦ x n i = b)).card :=
          (card_union_of_disjoint hdisj).symm
      _ ≤ (univ : Finset (Fin n)).card := card_le_univ _
      _ = n := Fintype.card_fin n
  have hcard_real : ((univ.filter fun i : Fin n ↦ x n i = a).card : ℝ) +
      ((univ.filter fun i : Fin n ↦ x n i = b).card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hcard
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hc_le : c ≤ 1 / 2 := by nlinarith
  exact ⟨c, ⟨hc0, hc_le⟩, hev⟩

/-- Canonical half-split initial configuration on $\mathrm{Fin}\,n \to \mathrm{Fin}\,k$ ($k \ge 2$),
assigning symbol $0$ to the first $\lfloor n / 2 \rfloor$ coordinates and symbol $1$ to the
remaining coordinates. -/
def halfSplitCubeSeq {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (i : Fin n) : Fin k :=
  if i.val < n / 2 then ⟨0, by omega⟩ else ⟨1, by omega⟩

/-- Unfolding formula for `ProbabilityTheory.halfSplitCubeSeq`. -/
theorem halfSplitCubeSeq_def {k : ℕ} (hk : 2 ≤ k) :
    halfSplitCubeSeq hk =
      fun n (i : Fin n) ↦ if i.val < n / 2 then ⟨0, by omega⟩ else ⟨1, by omega⟩ := by
  rfl

@[simp, grind =]
theorem halfSplitCubeSeq_apply {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (i : Fin n) :
    halfSplitCubeSeq hk n i = if i.val < n / 2 then ⟨0, by omega⟩ else ⟨1, by omega⟩ := by
  rfl

/-- For every alphabet size $k \ge 2$, `halfSplitCubeSeq hk` is two-symbol balanced. -/
theorem isTwoSymbolBalancedSeq_halfSplitCubeSeq {k : ℕ} (hk : 2 ≤ k) :
    IsTwoSymbolBalancedSeq (halfSplitCubeSeq hk) := by
  refine ⟨1 / 4, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b]
  have hlt_card : (univ.filter fun i : Fin n ↦ i.val < n / 2).card = n / 2 := by
    refine (Finset.card_bij (fun i _ ↦ i.val)
      (fun i hi ↦ mem_range.mpr (mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, by have := mem_range.mp hm; omega⟩,
        mem_filter.mpr ⟨mem_univ _, mem_range.mp hm⟩, rfl⟩)).trans (card_range (n / 2))
  refine ⟨a, b, hab, ?_, ?_⟩
  · have hfilt : (univ.filter fun i : Fin n ↦ halfSplitCubeSeq hk n i = a) =
        univ.filter fun i : Fin n ↦ i.val < n / 2 := by
      ext i
      simp only [mem_filter, mem_univ, true_and, halfSplitCubeSeq_apply]
      split_ifs with hi
      · exact iff_of_true rfl hi
      · exact iff_of_false (by simp [a]) hi
    rw [hfilt, hlt_card]
    have hnat : n ≤ 4 * (n / 2) := by omega
    have hreal : (n : ℝ) ≤ 4 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  · have hfilt : (univ.filter fun i : Fin n ↦ halfSplitCubeSeq hk n i = b) =
        univ.filter fun i : Fin n ↦ ¬ i.val < n / 2 := by
      ext i
      simp only [mem_filter, mem_univ, true_and, halfSplitCubeSeq_apply]
      split_ifs with hi
      · exact iff_of_false (by simp [b]) (not_not.mpr hi)
      · exact iff_of_true rfl hi
    have hcard : (univ.filter fun i : Fin n ↦ ¬ i.val < n / 2).card = n - n / 2 := by
      have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
        (p := fun i : Fin n ↦ i.val < n / 2)
      rw [hlt_card, card_univ, Fintype.card_fin] at hsum
      omega
    rw [hfilt, hcard]
    have hnat : n ≤ 4 * (n - n / 2) := by omega
    have hreal : (n : ℝ) ≤ 4 * ((n - n / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith

/-- A two-symbol balanced sequence $x_n : \mathrm{Fin}\,n \to \mathrm{Fin}\,k$ exists if and only
if $2 \le k$. -/
theorem exists_isTwoSymbolBalancedSeq_iff {k : ℕ} :
    (∃ x : ∀ n : ℕ, Fin n → Fin k, IsTwoSymbolBalancedSeq x) ↔ 2 ≤ k :=
  ⟨fun ⟨_, hx⟩ ↦ hx.two_le,
    fun hk ↦ ⟨halfSplitCubeSeq hk, isTwoSymbolBalancedSeq_halfSplitCubeSeq hk⟩⟩

end ConjecturesAndBaseCases

end ProbabilityTheory
