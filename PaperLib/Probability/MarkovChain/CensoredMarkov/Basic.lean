module

public import PaperLib.Probability.MarkovChain.MartinBoundary.GreenKernel
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import PaperLib.Probability.MarkovChain.PositiveRecurrence
import TauCeti.Probability.Kernel.Invariance

/-!
# Censored Markov Chains, Exterior Taboo Powers, and $\ell_1$ Truncation Optimality

This module develops the foundational theory of censored Markov chains on countable state spaces
indexed by $\mathbb{N}$ for a finite truncation threshold $\alpha \in \mathbb{N}$, partitioning
$\mathbb{N}$ into the finite state set $\mathcal{A} = \{0, \dots, \alpha\}$ and its infinite
complement $\mathcal{B} = \{\alpha + 1, \alpha + 2, \dots\}$:

1. **Exterior taboo powers and censored transition matrix**: $m$-step exterior taboo transition
   probabilities `PaperLib.ProbabilityTheory.tabooExteriorPow`
   ($Q_{\mathcal{B},\mathcal{B}}^{(m)}(a, b)$), exterior first-return probabilities
   `PaperLib.ProbabilityTheory.exteriorFirstReturn` ($R_{\mathcal{B},\mathcal{A}}(a, j)$), the
   censored stochastic matrix `PaperLib.ProbabilityTheory.censoredMatrix` ($Q^{\mathcal{A}}$) on
   $\mathrm{Fin}(\alpha + 1)$, and the normalized censored stationary vector
   `PaperLib.ProbabilityTheory.censoredStationaryDist` ($\pi^{(\alpha)}$).
2. **Row-stochasticity, stationarity, and irreducibility**: finite-horizon path decomposition
   (`PaperLib.ProbabilityTheory.tabooExteriorPow_path_decomposition`), row-stochasticity
   `PaperLib.ProbabilityTheory.isStochasticMatrix_censoredMatrix` under almost-sure exterior
   absorption, preservation of stationarity
   `PaperLib.ProbabilityTheory.isProbDist_censoredStationaryDist` and
   `PaperLib.ProbabilityTheory.isStationaryMeasure_censoredStationaryDist`, and automatic
   verification of both positive truncation mass and exterior absorption for irreducible
   positive-recurrent chains via
   `PaperLib.ProbabilityTheory.exists_pos_sum_and_tendsto_tabooExteriorPow_of_isIrreducible`.
3. **$\ell_1$ optimality of the censored stationary distribution**: truncation error
   `PaperLib.ProbabilityTheory.truncationL1Error`, the universal lower bound
   `PaperLib.ProbabilityTheory.two_mul_tail_le_truncationL1Error`, and exact equality
   `PaperLib.ProbabilityTheory.truncationL1Error_censoredStationaryDist` achieved by
   $\pi^{(\alpha)}$.
4. **Infinite-state witnesses**: an irreducible geometric-reset Markov chain on $\mathbb{N}$
   inhabiting all positive hypotheses simultaneously, and a deterministic right-shift chain on
   $\mathbb{N}$ showing sharpness of the exterior absorption condition.

## Main declarations

* `PaperLib.ProbabilityTheory.tabooExteriorPow`,
  `PaperLib.ProbabilityTheory.tabooExteriorPow_def`,
  `PaperLib.ProbabilityTheory.tabooExteriorPow_zero`,
  `PaperLib.ProbabilityTheory.tabooExteriorPow_succ`,
  `PaperLib.ProbabilityTheory.tabooExteriorPow_succ_right`,
  `PaperLib.ProbabilityTheory.tabooExteriorPow_path_decomposition`.
* `PaperLib.ProbabilityTheory.exteriorFirstReturn`,
  `PaperLib.ProbabilityTheory.exteriorFirstReturn_def`,
  `PaperLib.ProbabilityTheory.exteriorFirstReturn_apply`,
  `PaperLib.ProbabilityTheory.sum_exteriorFirstReturn_eq_one`.
* `PaperLib.ProbabilityTheory.censoredMatrix`, `PaperLib.ProbabilityTheory.censoredMatrix_def`,
  `PaperLib.ProbabilityTheory.censoredMatrix_apply`,
  `PaperLib.ProbabilityTheory.isStochasticMatrix_censoredMatrix`.
* `PaperLib.ProbabilityTheory.censoredStationaryDist`,
  `PaperLib.ProbabilityTheory.censoredStationaryDist_def`,
  `PaperLib.ProbabilityTheory.censoredStationaryDist_apply`,
  `PaperLib.ProbabilityTheory.isProbDist_censoredStationaryDist`,
  `PaperLib.ProbabilityTheory.isStationaryMeasure_censoredStationaryDist`.
* `PaperLib.ProbabilityTheory.exists_pos_sum_and_tendsto_tabooExteriorPow_of_isIrreducible`,
  `PaperLib.ProbabilityTheory.isStochasticMatrix_censoredMatrix_of_isIrreducible`,
  `PaperLib.ProbabilityTheory.isProbDist_censoredStationaryDist_of_isIrreducible`,
  `PaperLib.ProbabilityTheory.isStationaryMeasure_censoredStationaryDist_of_isIrreducible`.
* `PaperLib.ProbabilityTheory.truncationL1Error`,
  `PaperLib.ProbabilityTheory.truncationL1Error_def`,
  `PaperLib.ProbabilityTheory.truncationL1Error_apply`,
  `PaperLib.ProbabilityTheory.two_mul_tail_le_truncationL1Error`,
  `PaperLib.ProbabilityTheory.truncationL1Error_censoredStationaryDist`.
* Witnesses: `PaperLib.ProbabilityTheory.geomResetMatrix`,
  `PaperLib.ProbabilityTheory.geomResetDist`,
  `PaperLib.ProbabilityTheory.isStochasticMatrix_geomResetMatrix`,
  `PaperLib.ProbabilityTheory.isIrreducible_geomResetMatrix`,
  `PaperLib.ProbabilityTheory.isStationary_geomResetDist`,
  `PaperLib.ProbabilityTheory.isStationaryMeasure_censoredMatrix_geomResetMatrix`,
  `PaperLib.ProbabilityTheory.rightShiftNat`,
  `PaperLib.ProbabilityTheory.isStochasticMatrix_rightShiftNat`,
  `PaperLib.ProbabilityTheory.not_tendsto_tabooExteriorPow_rightShiftNat`,
  `PaperLib.ProbabilityTheory.not_isStochasticMatrix_censoredMatrix_rightShiftNat`.

## References

* Yiqiang Q. Zhao and Daniel Liu, *The censored Markov chain and the best augmentation*,
  Journal of Applied Probability (1996), `doi:10.1017/s0021900200100063`.
* Sean P. Meyn and Richard L. Tweedie, *Markov Chains and Stochastic Stability*,
  Springer (1993), `doi:10.1007/978-1-4471-3267-7`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Private Tonelli, series-splitting, and dominated-convergence helpers -/

section PrivateHelpers

private lemma tsum_comm_of_nonneg {ι κ : Type*} {f : ι → κ → ℝ} (hf : ∀ i j, 0 ≤ f i j)
    (hi : ∀ i, Summable (f i)) (hsum : Summable (fun i ↦ ∑' j, f i j)) :
    (∀ j, Summable (fun i ↦ f i j)) ∧ Summable (fun j ↦ ∑' i, f i j) ∧
      ∑' j, ∑' i, f i j = ∑' i, ∑' j, f i j := by
  set S : ℝ := ∑' i, ∑' j, f i j
  have hS_nn : 0 ≤ S := tsum_nonneg fun i ↦ tsum_nonneg (hf i)
  have hcomm : ∑' j, ∑' i, ENNReal.ofReal (f i j) = ENNReal.ofReal S := by
    rw [tsum_comm]
    simp_rw [← ENNReal.ofReal_tsum_of_nonneg (hf _) (hi _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ tsum_nonneg (hf i)) hsum]
  have hj : ∀ j, Summable (fun i ↦ f i j) := by
    intro j
    have hle : ∑' i, ENNReal.ofReal (f i j) ≤ ENNReal.ofReal S :=
      hcomm ▸ le_tsum (fun j' ↦ ∑' i, ENNReal.ofReal (f i j')) j
    have hsum_enn := ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)
    have heq : (fun i ↦ (ENNReal.ofReal (f i j)).toReal) = fun i ↦ f i j := by
      ext i; exact ENNReal.toReal_ofReal (hf i j)
    rwa [heq] at hsum_enn
  have hofReal_col : ∀ j, ENNReal.ofReal (∑' i, f i j) = ∑' i, ENNReal.ofReal (f i j) :=
    fun j ↦ ENNReal.ofReal_tsum_of_nonneg (fun i ↦ hf i j) (hj j)
  have hcol_enn : ∑' j, ENNReal.ofReal (∑' i, f i j) = ENNReal.ofReal S := by
    simp_rw [hofReal_col]; exact hcomm
  have hsum' : Summable (fun j ↦ ∑' i, f i j) := by
    have hs := ENNReal.summable_toReal (hcol_enn ▸ ENNReal.ofReal_ne_top)
    have heq : (fun j ↦ (ENNReal.ofReal (∑' i, f i j)).toReal) = fun j ↦ ∑' i, f i j := by
      ext j; exact ENNReal.toReal_ofReal (tsum_nonneg fun i ↦ hf i j)
    rwa [heq] at hs
  refine ⟨hj, hsum', ?_⟩
  refine (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun j ↦ tsum_nonneg fun i ↦ hf i j) hS_nn).mp
    ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun j ↦ tsum_nonneg fun i ↦ hf i j) hsum']
  exact hcol_enn

private lemma summable_nat_add_shifted {f : ℕ → ℝ} (α : ℕ) (hf : Summable f) :
    Summable (fun a : ℕ ↦ f (α + 1 + a)) := by
  have h := (summable_nat_add_iff (α + 1)).mpr hf
  simpa [Nat.add_comm] using h

private lemma sum_add_tsum_split {f : ℕ → ℝ} (α : ℕ) (hf : Summable f) :
    (∑ j : Fin (α + 1), f j.val) + ∑' a : ℕ, f (α + 1 + a) = ∑' v : ℕ, f v := by
  have h := hf.sum_add_tsum_nat_add (α + 1)
  rw [← Fin.sum_univ_eq_sum_range f (α + 1)] at h
  simpa [Nat.add_comm] using h

private lemma summable_mul_of_isStochasticMatrix {Q : ℕ → ℕ → ℝ}
    (hQ : Kernel.IsStochasticMatrix Q) {π : ℕ → ℝ} (hπ_nonneg : ∀ k, 0 ≤ π k)
    (hπ_sum : Summable π) (j : ℕ) : Summable (fun i ↦ π i * Q i j) :=
  Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hπ_nonneg i) (hQ.nonneg i j))
    (fun i ↦ mul_le_of_le_one_right (hπ_nonneg i) (hQ.le_one i j)) hπ_sum

private lemma tendsto_sum_range_zero {g : ℕ → ℕ → ℝ}
    (hlim : ∀ a, Tendsto (fun n ↦ g n a) atTop (𝓝 0)) (K : ℕ) :
    Tendsto (fun n ↦ ∑ a ∈ Finset.range K, g n a) atTop (𝓝 0) := by
  induction K with
  | zero => simp
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    simpa using ih.add (hlim k)

private lemma tendsto_tsum_nonneg_of_dominated {g : ℕ → ℕ → ℝ} {bound : ℕ → ℝ}
    (hg_nonneg : ∀ n a, 0 ≤ g n a) (hg_le : ∀ n a, g n a ≤ bound a)
    (hbound : Summable bound) (hlim : ∀ a, Tendsto (fun n ↦ g n a) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑' a : ℕ, g n a) atTop (𝓝 0) := by
  have hg_sum : ∀ n, Summable (g n) :=
    fun n ↦ Summable.of_nonneg_of_le (hg_nonneg n) (hg_le n) hbound
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail : Tendsto (fun K : ℕ ↦ ∑' a : ℕ, bound (a + K)) atTop (𝓝 0) := by
    have hsplit : ∀ K : ℕ, ∑' a : ℕ, bound (a + K) =
        (∑' a : ℕ, bound a) - ∑ a ∈ Finset.range K, bound a :=
      fun K ↦ eq_sub_of_add_eq' (hbound.sum_add_tsum_nat_add K)
    simp_rw [hsplit]
    have hsub : Tendsto (fun K : ℕ ↦ (∑' a : ℕ, bound a) - ∑ a ∈ Finset.range K, bound a)
        atTop (𝓝 ((∑' a : ℕ, bound a) - ∑' a : ℕ, bound a)) :=
      tendsto_const_nhds.sub hbound.hasSum.tendsto_sum_nat
    simpa [sub_self] using hsub
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htail) (ε / 2) (half_pos hε)
  have hK_lt : ∑' a : ℕ, bound (a + K) < ε / 2 := by
    have hnn : 0 ≤ ∑' a : ℕ, bound (a + K) :=
      tsum_nonneg fun a ↦ (hg_nonneg 0 (a + K)).trans (hg_le 0 (a + K))
    simpa [Real.dist_eq, abs_of_nonneg hnn] using hK K le_rfl
  have hfin_lim := tendsto_sum_range_zero hlim K
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hfin_lim) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hfin_lt : ∑ a ∈ Finset.range K, g n a < ε / 2 := by
    have hnn : 0 ≤ ∑ a ∈ Finset.range K, g n a :=
      Finset.sum_nonneg fun a _ ↦ hg_nonneg n a
    simpa [Real.dist_eq, abs_of_nonneg hnn] using hN n hn
  have htail_le : ∑' a : ℕ, g n (a + K) ≤ ∑' a : ℕ, bound (a + K) :=
    Summable.tsum_le_tsum (fun a ↦ hg_le n (a + K))
      ((summable_nat_add_iff K).mpr (hg_sum n)) ((summable_nat_add_iff K).mpr hbound)
  have hsum_nn : 0 ≤ ∑' a : ℕ, g n a := tsum_nonneg (hg_nonneg n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsum_nn, ← (hg_sum n).sum_add_tsum_nat_add K]
  linarith

end PrivateHelpers

/-! ### 1. Exterior Taboo Powers, Censored Matrix, and Truncation Error -/

section Definitions

/-- The $m$-step exterior taboo transition probability
$Q_{\mathcal{B},\mathcal{B}}^{(m)}(a, b)$ for $a, b \in \mathbb{N}$ on the exterior block
$\mathcal{B} = \{\alpha + 1 + c : c \in \mathbb{N}\}$, defined recursively by
$Q_{\mathcal{B},\mathcal{B}}^{(0)}(a, b) = \delta_{a, b}$ and
$Q_{\mathcal{B},\mathcal{B}}^{(m + 1)}(a, b) = \sum_{c = 0}^{\infty}
Q(\alpha + 1 + a, \alpha + 1 + c)\, Q_{\mathcal{B},\mathcal{B}}^{(m)}(c, b)$. -/
noncomputable def tabooExteriorPow (Q : ℕ → ℕ → ℝ) (α : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0, a, b => if a = b then 1 else 0
  | m + 1, a, b => ∑' c : ℕ, Q (α + 1 + a) (α + 1 + c) * tabooExteriorPow Q α m c b

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.tabooExteriorPow`. -/
lemma tabooExteriorPow_def (Q : ℕ → ℕ → ℝ) (α m a b : ℕ) :
    tabooExteriorPow Q α m a b = match m with
      | 0 => if a = b then 1 else 0
      | m + 1 => ∑' c : ℕ, Q (α + 1 + a) (α + 1 + c) * tabooExteriorPow Q α m c b := by
  cases m <;> rfl

/-- Zero-step evaluation of `PaperLib.ProbabilityTheory.tabooExteriorPow`. -/
@[simp, grind =]
lemma tabooExteriorPow_zero (Q : ℕ → ℕ → ℝ) (α a b : ℕ) :
    tabooExteriorPow Q α 0 a b = if a = b then 1 else 0 := by
  rfl

/-- One-step left recursion for `PaperLib.ProbabilityTheory.tabooExteriorPow`. -/
@[simp, grind =]
lemma tabooExteriorPow_succ (Q : ℕ → ℕ → ℝ) (α m a b : ℕ) :
    tabooExteriorPow Q α (m + 1) a b =
      ∑' c : ℕ, Q (α + 1 + a) (α + 1 + c) * tabooExteriorPow Q α m c b := by
  rfl

/-- The exterior first-return probability $R_{\mathcal{B},\mathcal{A}}(a, j)$ into state
$j \in \mathrm{Fin}(\alpha + 1)$ starting from exterior state $\alpha + 1 + a \in \mathcal{B}$:
$$R_{\mathcal{B},\mathcal{A}}(a, j) :=
  \sum_{m = 0}^{\infty} \sum_{b = 0}^{\infty}
    Q_{\mathcal{B},\mathcal{B}}^{(m)}(a, b)\, Q(\alpha + 1 + b, j.\mathrm{val}).$$ -/
noncomputable def exteriorFirstReturn (Q : ℕ → ℕ → ℝ) (α a : ℕ) (j : Fin (α + 1)) : ℝ :=
  ∑' m : ℕ, ∑' b : ℕ, tabooExteriorPow Q α m a b * Q (α + 1 + b) j.val

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.exteriorFirstReturn`. -/
lemma exteriorFirstReturn_def (Q : ℕ → ℕ → ℝ) (α a : ℕ) (j : Fin (α + 1)) :
    exteriorFirstReturn Q α a j =
      ∑' m : ℕ, ∑' b : ℕ, tabooExteriorPow Q α m a b * Q (α + 1 + b) j.val := by
  rfl

/-- Entrywise evaluation of `PaperLib.ProbabilityTheory.exteriorFirstReturn`. -/
@[simp, grind =]
lemma exteriorFirstReturn_apply (Q : ℕ → ℕ → ℝ) (α a : ℕ) (j : Fin (α + 1)) :
    exteriorFirstReturn Q α a j =
      ∑' m : ℕ, ∑' b : ℕ, tabooExteriorPow Q α m a b * Q (α + 1 + b) j.val := by
  rfl

/-- The censored transition matrix $Q^{\mathcal{A}}$ on $\mathrm{Fin}(\alpha + 1)$ associated to
$Q : \mathbb{N} \to \mathbb{N} \to \mathbb{R}$ and truncation threshold $\alpha \in \mathbb{N}$:
$$Q^{\mathcal{A}}_{i, j} := Q(i.\mathrm{val}, j.\mathrm{val}) +
  \sum_{a = 0}^{\infty} Q(i.\mathrm{val}, \alpha + 1 + a)\,
  R_{\mathcal{B},\mathcal{A}}(a, j).$$ -/
noncomputable def censoredMatrix (Q : ℕ → ℕ → ℝ) (α : ℕ) :
    Matrix (Fin (α + 1)) (Fin (α + 1)) ℝ :=
  fun i j ↦ Q i.val j.val + ∑' a : ℕ, Q i.val (α + 1 + a) * exteriorFirstReturn Q α a j

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.censoredMatrix`. -/
lemma censoredMatrix_def (Q : ℕ → ℕ → ℝ) (α : ℕ) :
    censoredMatrix Q α =
      fun i j ↦ Q i.val j.val + ∑' a : ℕ, Q i.val (α + 1 + a) * exteriorFirstReturn Q α a j := by
  rfl

/-- Entrywise evaluation of `PaperLib.ProbabilityTheory.censoredMatrix`. -/
@[simp, grind =]
lemma censoredMatrix_apply (Q : ℕ → ℕ → ℝ) (α : ℕ) (i j : Fin (α + 1)) :
    censoredMatrix Q α i j =
      Q i.val j.val + ∑' a : ℕ, Q i.val (α + 1 + a) * exteriorFirstReturn Q α a j := by
  rfl

/-- The normalized censored restriction $\pi^{(\alpha)}$ of a sequence
$\pi : \mathbb{N} \to \mathbb{R}$ to $\mathrm{Fin}(\alpha + 1)$, given by
$\pi^{(\alpha)}_k = \pi(k.\mathrm{val}) / \sum_{i : \mathrm{Fin}(\alpha + 1)} \pi(i.\mathrm{val})$.
-/
noncomputable def censoredStationaryDist (π : ℕ → ℝ) (α : ℕ) : Fin (α + 1) → ℝ :=
  fun k ↦ π k.val / ∑ i : Fin (α + 1), π i.val

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.censoredStationaryDist`. -/
lemma censoredStationaryDist_def (π : ℕ → ℝ) (α : ℕ) :
    censoredStationaryDist π α = fun k ↦ π k.val / ∑ i : Fin (α + 1), π i.val := by
  rfl

/-- Entrywise evaluation of `PaperLib.ProbabilityTheory.censoredStationaryDist`. -/
@[simp, grind =]
lemma censoredStationaryDist_apply (π : ℕ → ℝ) (α : ℕ) (k : Fin (α + 1)) :
    censoredStationaryDist π α k = π k.val / ∑ i : Fin (α + 1), π i.val := by
  rfl

/-- The $\ell_1$ truncation error between a finite approximation
$\tilde{\pi} : \mathrm{Fin}(\alpha + 1) \to \mathbb{R}$ (extended by $0$ above $\alpha$) and a
distribution $\pi : \mathbb{N} \to \mathbb{R}$:
$$\ell_1(\alpha; \tilde{\pi}) :=
  \sum_{k : \mathrm{Fin}(\alpha + 1)} |\tilde{\pi}_k - \pi(k.\mathrm{val})| +
    \sum_{k = 0}^{\infty} \pi(\alpha + 1 + k).$$ -/
noncomputable def truncationL1Error (π : ℕ → ℝ) (α : ℕ) (πTilde : Fin (α + 1) → ℝ) : ℝ :=
  (∑ k : Fin (α + 1), |πTilde k - π k.val|) + ∑' k : ℕ, π (α + 1 + k)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.truncationL1Error`. -/
lemma truncationL1Error_def (π : ℕ → ℝ) (α : ℕ) (πTilde : Fin (α + 1) → ℝ) :
    truncationL1Error π α πTilde =
      (∑ k : Fin (α + 1), |πTilde k - π k.val|) + ∑' k : ℕ, π (α + 1 + k) := by
  rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.truncationL1Error`. -/
@[simp, grind =]
lemma truncationL1Error_apply (π : ℕ → ℝ) (α : ℕ) (πTilde : Fin (α + 1) → ℝ) :
    truncationL1Error π α πTilde =
      (∑ k : Fin (α + 1), |πTilde k - π k.val|) + ∑' k : ℕ, π (α + 1 + k) := by
  rfl

end Definitions

/-! ### 2. Taboo Power Identities, Path Decomposition, and Row-Stochasticity -/

section CensoredStochastic

/-- Every entry of `PaperLib.ProbabilityTheory.tabooExteriorPow` is nonnegative whenever `Q` has
nonnegative entries. -/
lemma tabooExteriorPow_nonneg {Q : ℕ → ℕ → ℝ} (hQ : ∀ u v, 0 ≤ Q u v) (α m a b : ℕ) :
    0 ≤ tabooExteriorPow Q α m a b := by
  induction m generalizing a b with
  | zero =>
    rw [tabooExteriorPow_zero]
    split_ifs <;> positivity
  | succ m ih =>
    rw [tabooExteriorPow_succ]
    exact tsum_nonneg fun c ↦ mul_nonneg (hQ _ _) (ih c b)

private lemma tabooExteriorPow_aux {Q : ℕ → ℕ → ℝ} (hQ : Kernel.IsStochasticMatrix Q) (α m : ℕ) :
    (∀ a, Summable (tabooExteriorPow Q α m a)) ∧
      (∀ a, ∑' b, tabooExteriorPow Q α m a b ≤ 1) ∧
      (∀ a c, tabooExteriorPow Q α (m + 1) a c =
        ∑' b, tabooExteriorPow Q α m a b * Q (α + 1 + b) (α + 1 + c)) := by
  have hB_sum : ∀ u : ℕ, Summable (fun b : ℕ ↦ Q u (α + 1 + b)) :=
    fun u ↦ summable_nat_add_shifted α (hQ.summable u)
  have hB_le : ∀ u : ℕ, ∑' b : ℕ, Q u (α + 1 + b) ≤ 1 := by
    intro u
    have hsplit := sum_add_tsum_split α (hQ.summable u)
    rw [hQ.tsum_eq_one u] at hsplit
    have hA_nn : 0 ≤ ∑ j : Fin (α + 1), Q u j.val :=
      Finset.sum_nonneg fun j _ ↦ hQ.nonneg u j.val
    linarith
  induction m with
  | zero =>
    refine ⟨fun a ↦ ?_, fun a ↦ ?_, fun a c ↦ ?_⟩
    · refine summable_of_ne_finset_zero (s := {a}) fun b hb ↦ ?_
      rw [tabooExteriorPow_zero, ite_eq_right (fun h ↦ hb (by simp [h]))]
    · simp [tabooExteriorPow_zero]
    · simp [tabooExteriorPow_succ, tabooExteriorPow_zero]
  | succ m ih =>
    obtain ⟨ih_sum, ih_le, ih_right⟩ := ih
    have hstep : ∀ a, Summable (tabooExteriorPow Q α (m + 1) a) ∧
        ∑' b, tabooExteriorPow Q α (m + 1) a b ≤ 1 := by
      intro a
      let g : ℕ → ℕ → ℝ := fun c b ↦ Q (α + 1 + a) (α + 1 + c) * tabooExteriorPow Q α m c b
      have hg_nn : ∀ c b, 0 ≤ g c b :=
        fun c b ↦ mul_nonneg (hQ.nonneg _ _) (tabooExteriorPow_nonneg hQ.nonneg α m c b)
      have hg_row : ∀ c, Summable (g c) := fun c ↦ (ih_sum c).mul_left _
      have hg_row_le : ∀ c, ∑' b, g c b ≤ Q (α + 1 + a) (α + 1 + c) := by
        intro c
        rw [tsum_mul_left]
        exact mul_le_of_le_one_right (hQ.nonneg _ _) (ih_le c)
      have hg_col_sum : Summable (fun c ↦ ∑' b, g c b) :=
        Summable.of_nonneg_of_le (fun c ↦ tsum_nonneg (hg_nn c)) hg_row_le (hB_sum (α + 1 + a))
      obtain ⟨_, hsum_b, hcomm⟩ := tsum_comm_of_nonneg hg_nn hg_row hg_col_sum
      refine ⟨hsum_b, ?_⟩
      change ∑' b, ∑' c, g c b ≤ 1
      rw [hcomm]
      exact (Summable.tsum_le_tsum hg_row_le hg_col_sum (hB_sum (α + 1 + a))).trans
        (hB_le (α + 1 + a))
    refine ⟨fun a ↦ (hstep a).1, fun a ↦ (hstep a).2, fun a c ↦ ?_⟩
    rw [tabooExteriorPow_succ]
    simp_rw [ih_right _ c]
    let f : ℕ → ℕ → ℝ := fun d b ↦
      Q (α + 1 + a) (α + 1 + d) * (tabooExteriorPow Q α m d b * Q (α + 1 + b) (α + 1 + c))
    have hf_nn : ∀ d b, 0 ≤ f d b := fun d b ↦
      mul_nonneg (hQ.nonneg _ _)
        (mul_nonneg (tabooExteriorPow_nonneg hQ.nonneg α m d b) (hQ.nonneg _ _))
    have hf_row : ∀ d, Summable (f d) := by
      intro d
      refine Summable.of_nonneg_of_le (hf_nn d) (fun b ↦ ?_)
        ((ih_sum d).mul_left (Q (α + 1 + a) (α + 1 + d)))
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (tabooExteriorPow_nonneg hQ.nonneg α m d b) (hQ.le_one _ _))
        (hQ.nonneg _ _)
    have hf_row_le : ∀ d, ∑' b, f d b ≤ Q (α + 1 + a) (α + 1 + d) := by
      intro d
      refine (Summable.tsum_le_tsum (fun b ↦ ?_) (hf_row d)
        ((ih_sum d).mul_left (Q (α + 1 + a) (α + 1 + d)))).trans ?_
      · exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (tabooExteriorPow_nonneg hQ.nonneg α m d b) (hQ.le_one _ _))
          (hQ.nonneg _ _)
      · rw [tsum_mul_left]
        exact mul_le_of_le_one_right (hQ.nonneg _ _) (ih_le d)
    have hf_col_sum : Summable (fun d ↦ ∑' b, f d b) :=
      Summable.of_nonneg_of_le (fun d ↦ tsum_nonneg (hf_nn d)) hf_row_le (hB_sum (α + 1 + a))
    obtain ⟨_, _, hcomm⟩ := tsum_comm_of_nonneg hf_nn hf_row hf_col_sum
    have hinner : ∀ d, Q (α + 1 + a) (α + 1 + d) *
        ∑' b, tabooExteriorPow Q α m d b * Q (α + 1 + b) (α + 1 + c) = ∑' b, f d b :=
      fun d ↦ (tsum_mul_left).symm
    simp_rw [hinner]
    rw [← hcomm]
    refine tsum_congr fun b ↦ ?_
    have hmul : (fun d ↦ f d b) =
        fun d ↦ (Q (α + 1 + a) (α + 1 + d) * tabooExteriorPow Q α m d b) *
          Q (α + 1 + b) (α + 1 + c) := by
      ext d; ring
    rw [hmul, tsum_mul_right, ← tabooExteriorPow_succ]

/-- Row summability of `PaperLib.ProbabilityTheory.tabooExteriorPow` for a row-stochastic matrix.
-/
lemma summable_tabooExteriorPow {Q : ℕ → ℕ → ℝ} (hQ : Kernel.IsStochasticMatrix Q)
    (α m a : ℕ) : Summable (tabooExteriorPow Q α m a) :=
  (tabooExteriorPow_aux hQ α m).1 a

/-- Every row sum of `PaperLib.ProbabilityTheory.tabooExteriorPow` is at most $1$. -/
lemma tsum_tabooExteriorPow_le_one {Q : ℕ → ℕ → ℝ} (hQ : Kernel.IsStochasticMatrix Q)
    (α m a : ℕ) : ∑' b : ℕ, tabooExteriorPow Q α m a b ≤ 1 :=
  (tabooExteriorPow_aux hQ α m).2.1 a

/-- Every entry of `PaperLib.ProbabilityTheory.tabooExteriorPow` is at most $1$. -/
lemma tabooExteriorPow_le_one {Q : ℕ → ℕ → ℝ} (hQ : Kernel.IsStochasticMatrix Q)
    (α m a b : ℕ) : tabooExteriorPow Q α m a b ≤ 1 :=
  (Summable.le_tsum (summable_tabooExteriorPow hQ α m a) b fun d _ ↦
    tabooExteriorPow_nonneg hQ.nonneg α m a d).trans (tsum_tabooExteriorPow_le_one hQ α m a)

/-- Right one-step Chapman–Kolmogorov recursion for `PaperLib.ProbabilityTheory.tabooExteriorPow`.
-/
lemma tabooExteriorPow_succ_right {Q : ℕ → ℕ → ℝ} (hQ : Kernel.IsStochasticMatrix Q)
    (α m a c : ℕ) :
    tabooExteriorPow Q α (m + 1) a c =
      ∑' b : ℕ, tabooExteriorPow Q α m a b * Q (α + 1 + b) (α + 1 + c) :=
  (tabooExteriorPow_aux hQ α m).2.2 a c

/-- Summability of `b ↦ PaperLib.ProbabilityTheory.tabooExteriorPow Q α m a b * Q (α + 1 + b) v`
for any `v : ℕ`. -/
lemma summable_tabooExteriorPow_mul_entry {Q : ℕ → ℕ → ℝ} (hQ : Kernel.IsStochasticMatrix Q)
    (α m a v : ℕ) : Summable (fun b : ℕ ↦ tabooExteriorPow Q α m a b * Q (α + 1 + b) v) :=
  Summable.of_nonneg_of_le
    (fun b ↦ mul_nonneg (tabooExteriorPow_nonneg hQ.nonneg α m a b) (hQ.nonneg _ _))
    (fun b ↦ mul_le_of_le_one_right (tabooExteriorPow_nonneg hQ.nonneg α m a b) (hQ.le_one _ _))
    (summable_tabooExteriorPow hQ α m a)

/-- **Finite-horizon exterior taboo path decomposition.** For every $M \in \mathbb{N}$ and
$a \in \mathbb{N}$, decomposing paths started at $\alpha + 1 + a \in \mathcal{B}$ by whether they
enter $\mathcal{A}$ before step $M$ or remain in $\mathcal{B}$ for $M$ steps yields
$$\sum_{m = 0}^{M - 1} \sum_{j = 0}^{\alpha} \sum_{b = 0}^{\infty}
    Q_{\mathcal{B},\mathcal{B}}^{(m)}(a, b)\, Q(\alpha + 1 + b, j) +
  \sum_{b = 0}^{\infty} Q_{\mathcal{B},\mathcal{B}}^{(M)}(a, b) = 1.$$ -/
theorem tabooExteriorPow_path_decomposition {Q : ℕ → ℕ → ℝ} (hQ : Kernel.IsStochasticMatrix Q)
    (α M a : ℕ) :
    (∑ m ∈ Finset.range M, ∑ j : Fin (α + 1),
        ∑' b : ℕ, tabooExteriorPow Q α m a b * Q (α + 1 + b) j.val) +
      ∑' b : ℕ, tabooExteriorPow Q α M a b = 1 := by
  induction M with
  | zero =>
    simp [tabooExteriorPow_zero]
  | succ M ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hstep : (∑ j : Fin (α + 1),
        ∑' b : ℕ, tabooExteriorPow Q α M a b * Q (α + 1 + b) j.val) +
        ∑' b : ℕ, tabooExteriorPow Q α (M + 1) a b =
        ∑' b : ℕ, tabooExteriorPow Q α M a b := by
      have hterm : ∀ b : ℕ, tabooExteriorPow Q α M a b =
          (∑ j : Fin (α + 1), tabooExteriorPow Q α M a b * Q (α + 1 + b) j.val) +
            ∑' c : ℕ, tabooExteriorPow Q α M a b * Q (α + 1 + b) (α + 1 + c) := by
        intro b
        have hsplit := sum_add_tsum_split α (hQ.summable (α + 1 + b))
        rw [hQ.tsum_eq_one (α + 1 + b)] at hsplit
        have h2 : ∑' c : ℕ, tabooExteriorPow Q α M a b * Q (α + 1 + b) (α + 1 + c) =
            tabooExteriorPow Q α M a b * ∑' c : ℕ, Q (α + 1 + b) (α + 1 + c) := tsum_mul_left
        rw [← Finset.mul_sum, h2, ← mul_add, hsplit, mul_one]
      have hsum1 : Summable (fun b : ℕ ↦
          ∑ j : Fin (α + 1), tabooExteriorPow Q α M a b * Q (α + 1 + b) j.val) :=
        summable_sum fun j _ ↦ summable_tabooExteriorPow_mul_entry hQ α M a j.val
      have hsum2 : Summable (fun b : ℕ ↦
          ∑' c : ℕ, tabooExteriorPow Q α M a b * Q (α + 1 + b) (α + 1 + c)) := by
        refine Summable.of_nonneg_of_le (fun b ↦ tsum_nonneg fun c ↦ ?_) (fun b ↦ ?_)
          (summable_tabooExteriorPow hQ α M a)
        · exact mul_nonneg (tabooExteriorPow_nonneg hQ.nonneg α M a b) (hQ.nonneg _ _)
        · have hrow : ∑' c : ℕ, Q (α + 1 + b) (α + 1 + c) ≤ 1 := by
            have hs := sum_add_tsum_split α (hQ.summable (α + 1 + b))
            rw [hQ.tsum_eq_one] at hs
            have hA : (0 : ℝ) ≤ ∑ j : Fin (α + 1), Q (α + 1 + b) j.val :=
              Finset.sum_nonneg fun j _ ↦ hQ.nonneg (α + 1 + b) j.val
            linarith
          rw [tsum_mul_left]
          exact mul_le_of_le_one_right (tabooExteriorPow_nonneg hQ.nonneg α M a b) hrow
      have htsum_eq : ∑' b : ℕ, tabooExteriorPow Q α M a b =
          (∑' b : ℕ, ∑ j : Fin (α + 1), tabooExteriorPow Q α M a b * Q (α + 1 + b) j.val) +
            ∑' b : ℕ, ∑' c : ℕ, tabooExteriorPow Q α M a b * Q (α + 1 + b) (α + 1 + c) := by
        rw [← hsum1.tsum_add hsum2]
        exact tsum_congr hterm
      rw [htsum_eq]
      congr 1
      · exact (Summable.tsum_finsetSum fun j _ ↦
          summable_tabooExteriorPow_mul_entry hQ α M a j.val).symm
      · let f : ℕ → ℕ → ℝ := fun b c ↦
          tabooExteriorPow Q α M a b * Q (α + 1 + b) (α + 1 + c)
        have hf_nn : ∀ b c, 0 ≤ f b c :=
          fun b c ↦ mul_nonneg (tabooExteriorPow_nonneg hQ.nonneg α M a b) (hQ.nonneg _ _)
        have hf_row : ∀ b, Summable (f b) :=
          fun b ↦ (summable_nat_add_shifted α (hQ.summable (α + 1 + b))).mul_left _
        obtain ⟨_, _, hcomm⟩ := tsum_comm_of_nonneg hf_nn hf_row hsum2
        change ∑' c, tabooExteriorPow Q α (M + 1) a c = ∑' b, ∑' c, f b c
        rw [← hcomm]
        exact tsum_congr fun c ↦ tabooExteriorPow_succ_right hQ α M a c
    rw [hstep, ih]

/-- Nonnegativity of `PaperLib.ProbabilityTheory.exteriorFirstReturn`. -/
lemma exteriorFirstReturn_nonneg {Q : ℕ → ℕ → ℝ} (hQ : ∀ u v, 0 ≤ Q u v) (α a : ℕ)
    (j : Fin (α + 1)) : 0 ≤ exteriorFirstReturn Q α a j :=
  tsum_nonneg fun m ↦ tsum_nonneg fun b ↦ mul_nonneg (tabooExteriorPow_nonneg hQ α m a b) (hQ _ _)

/-- Summability over steps $m \in \mathbb{N}$ in
`PaperLib.ProbabilityTheory.exteriorFirstReturn`. -/
lemma summable_exteriorFirstReturn_inner {Q : ℕ → ℕ → ℝ} (hQ : Kernel.IsStochasticMatrix Q)
    (α a : ℕ) (j : Fin (α + 1)) :
    Summable (fun m : ℕ ↦ ∑' b : ℕ, tabooExteriorPow Q α m a b * Q (α + 1 + b) j.val) := by
  refine summable_of_sum_range_le (c := 1) (fun m ↦ tsum_nonneg fun b ↦
    mul_nonneg (tabooExteriorPow_nonneg hQ.nonneg α m a b) (hQ.nonneg _ _)) (fun M ↦ ?_)
  have hdecomp := tabooExteriorPow_path_decomposition hQ α M a
  have htail_nn : 0 ≤ ∑' b : ℕ, tabooExteriorPow Q α M a b :=
    tsum_nonneg fun b ↦ tabooExteriorPow_nonneg hQ.nonneg α M a b
  have hsum_le : ∑ m ∈ Finset.range M,
      (∑' b : ℕ, tabooExteriorPow Q α m a b * Q (α + 1 + b) j.val) ≤
      ∑ m ∈ Finset.range M, ∑ j' : Fin (α + 1),
        ∑' b : ℕ, tabooExteriorPow Q α m a b * Q (α + 1 + b) j'.val :=
    Finset.sum_le_sum fun m _ ↦ Finset.single_le_sum
      (f := fun j' : Fin (α + 1) ↦ ∑' b : ℕ, tabooExteriorPow Q α m a b * Q (α + 1 + b) j'.val)
      (fun j' _ ↦ tsum_nonneg fun b ↦
        mul_nonneg (tabooExteriorPow_nonneg hQ.nonneg α m a b) (hQ.nonneg _ _))
      (Finset.mem_univ j)
  linarith

/-- Total exterior first-return mass
$\sum_{j : \mathrm{Fin}(\alpha + 1)} R_{\mathcal{B},\mathcal{A}}(a, j)$ is at most $1$ for any
row-stochastic matrix $Q$. -/
lemma sum_exteriorFirstReturn_le_one {Q : ℕ → ℕ → ℝ} (hQ : Kernel.IsStochasticMatrix Q)
    (α a : ℕ) : ∑ j : Fin (α + 1), exteriorFirstReturn Q α a j ≤ 1 := by
  have hle_M : ∀ M : ℕ, ∑ m ∈ Finset.range M, ∑ j : Fin (α + 1),
      (∑' b : ℕ, tabooExteriorPow Q α m a b * Q (α + 1 + b) j.val) ≤ 1 := by
    intro M
    have hdecomp := tabooExteriorPow_path_decomposition hQ α M a
    have htail : (0 : ℝ) ≤ ∑' b : ℕ, tabooExteriorPow Q α M a b :=
      tsum_nonneg fun b ↦ tabooExteriorPow_nonneg hQ.nonneg α M a b
    linarith
  have htsum_le : ∑' m : ℕ, ∑ j : Fin (α + 1),
      (∑' b : ℕ, tabooExteriorPow Q α m a b * Q (α + 1 + b) j.val) ≤ 1 :=
    Real.tsum_le_of_sum_range_le (fun m ↦ Finset.sum_nonneg fun j _ ↦ tsum_nonneg fun b ↦
      mul_nonneg (tabooExteriorPow_nonneg hQ.nonneg α m a b) (hQ.nonneg _ _)) hle_M
  have hswap : ∑ j : Fin (α + 1), exteriorFirstReturn Q α a j =
      ∑' m : ℕ, ∑ j : Fin (α + 1),
        ∑' b : ℕ, tabooExteriorPow Q α m a b * Q (α + 1 + b) j.val := by
    simp_rw [exteriorFirstReturn_apply]
    exact (Summable.tsum_finsetSum fun j _ ↦ summable_exteriorFirstReturn_inner hQ α a j).symm
  rwa [hswap]

/-- Every entry of `PaperLib.ProbabilityTheory.exteriorFirstReturn` is at most $1$. -/
lemma exteriorFirstReturn_le_one {Q : ℕ → ℕ → ℝ} (hQ : Kernel.IsStochasticMatrix Q)
    (α a : ℕ) (j : Fin (α + 1)) : exteriorFirstReturn Q α a j ≤ 1 :=
  (Finset.single_le_sum (fun j' _ ↦ exteriorFirstReturn_nonneg hQ.nonneg α a j')
    (Finset.mem_univ j)).trans (sum_exteriorFirstReturn_le_one hQ α a)

/-- Under almost-sure exterior absorption, the exterior first-return probabilities sum to $1$:
$\sum_{j : \mathrm{Fin}(\alpha + 1)} R_{\mathcal{B},\mathcal{A}}(a, j) = 1$. -/
lemma sum_exteriorFirstReturn_eq_one {Q : ℕ → ℕ → ℝ} (hQ : Kernel.IsStochasticMatrix Q)
    {α : ℕ} (hAbs : ∀ a, Tendsto (fun m ↦ ∑' b, tabooExteriorPow Q α m a b) atTop (𝓝 0))
    (a : ℕ) : ∑ j : Fin (α + 1), exteriorFirstReturn Q α a j = 1 := by
  have hsum_j : Summable (fun m : ℕ ↦ ∑ j : Fin (α + 1),
      ∑' b : ℕ, tabooExteriorPow Q α m a b * Q (α + 1 + b) j.val) :=
    summable_sum fun j _ ↦ summable_exteriorFirstReturn_inner hQ α a j
  have hlim1 : Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.range M, ∑ j : Fin (α + 1),
      ∑' b : ℕ, tabooExteriorPow Q α m a b * Q (α + 1 + b) j.val) atTop
      (𝓝 (∑' m : ℕ, ∑ j : Fin (α + 1),
        ∑' b : ℕ, tabooExteriorPow Q α m a b * Q (α + 1 + b) j.val)) :=
    hsum_j.hasSum.tendsto_sum_nat
  have hpartial : ∀ M : ℕ, (∑ m ∈ Finset.range M, ∑ j : Fin (α + 1),
      ∑' b : ℕ, tabooExteriorPow Q α m a b * Q (α + 1 + b) j.val) =
      1 - ∑' b : ℕ, tabooExteriorPow Q α M a b :=
    fun M ↦ eq_sub_of_add_eq (tabooExteriorPow_path_decomposition hQ α M a)
  have hlim2 : Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.range M, ∑ j : Fin (α + 1),
      ∑' b : ℕ, tabooExteriorPow Q α m a b * Q (α + 1 + b) j.val) atTop (𝓝 (1 - 0)) := by
    simp_rw [hpartial]
    exact tendsto_const_nhds.sub (hAbs a)
  have heq : ∑' m : ℕ, ∑ j : Fin (α + 1),
      ∑' b : ℕ, tabooExteriorPow Q α m a b * Q (α + 1 + b) j.val = 1 := by
    simpa using tendsto_nhds_unique hlim1 hlim2
  simp_rw [exteriorFirstReturn_apply]
  rw [← Summable.tsum_finsetSum fun j _ ↦ summable_exteriorFirstReturn_inner hQ α a j]
  exact heq

/-- Every entry of `PaperLib.ProbabilityTheory.censoredMatrix` is nonnegative. -/
lemma censoredMatrix_nonneg {Q : ℕ → ℕ → ℝ} (hQ : ∀ u v, 0 ≤ Q u v) (α : ℕ)
    (i j : Fin (α + 1)) : 0 ≤ censoredMatrix Q α i j := by
  rw [censoredMatrix_apply]
  exact add_nonneg (hQ _ _)
    (tsum_nonneg fun a ↦ mul_nonneg (hQ _ _) (exteriorFirstReturn_nonneg hQ α a j))

/-- Summability of
`a ↦ Q i.val (α + 1 + a) * PaperLib.ProbabilityTheory.exteriorFirstReturn Q α a j`. -/
lemma summable_mul_exteriorFirstReturn {Q : ℕ → ℕ → ℝ} (hQ : Kernel.IsStochasticMatrix Q)
    (α : ℕ) (i j : Fin (α + 1)) :
    Summable (fun a : ℕ ↦ Q i.val (α + 1 + a) * exteriorFirstReturn Q α a j) :=
  Summable.of_nonneg_of_le
    (fun a ↦ mul_nonneg (hQ.nonneg _ _) (exteriorFirstReturn_nonneg hQ.nonneg α a j))
    (fun a ↦ mul_le_of_le_one_right (hQ.nonneg _ _) (exteriorFirstReturn_le_one hQ α a j))
    (summable_nat_add_shifted α (hQ.summable i.val))

/-- **Row-stochasticity of the censored transition matrix.** If $Q$ is row-stochastic on
$\mathbb{N}$ and every exterior state hits $\mathcal{A}$ almost surely, then
`PaperLib.ProbabilityTheory.censoredMatrix Q α` is row-stochastic on $\mathrm{Fin}(\alpha + 1)$.
-/
theorem isStochasticMatrix_censoredMatrix {Q : ℕ → ℕ → ℝ} (hQ : Kernel.IsStochasticMatrix Q)
    {α : ℕ} (hAbs : ∀ a, Tendsto (fun m ↦ ∑' b, tabooExteriorPow Q α m a b) atTop (𝓝 0)) :
    IsStochasticMatrix (censoredMatrix Q α) := by
  refine ⟨censoredMatrix_nonneg hQ.nonneg α, fun i ↦ ?_⟩
  simp_rw [censoredMatrix_apply, Finset.sum_add_distrib]
  rw [← Summable.tsum_finsetSum fun j _ ↦ summable_mul_exteriorFirstReturn hQ α i j]
  have hinner : ∀ a : ℕ,
      (∑ j : Fin (α + 1), Q i.val (α + 1 + a) * exteriorFirstReturn Q α a j) =
        Q i.val (α + 1 + a) := by
    intro a
    rw [← Finset.mul_sum, sum_exteriorFirstReturn_eq_one hQ hAbs a, mul_one]
  simp_rw [hinner]
  rw [sum_add_tsum_split α (hQ.summable i.val), hQ.tsum_eq_one i.val]

end CensoredStochastic

/-! ### 3. Stationarity of the Censored Distribution -/

section CensoredStationary

/-- Every entry of `PaperLib.ProbabilityTheory.censoredStationaryDist` is nonnegative when `π ≥ 0`.
-/
lemma censoredStationaryDist_nonneg {π : ℕ → ℝ} (hπ_nonneg : ∀ k, 0 ≤ π k) (α : ℕ)
    (k : Fin (α + 1)) : 0 ≤ censoredStationaryDist π α k :=
  div_nonneg (hπ_nonneg k.val) (Finset.sum_nonneg fun i _ ↦ hπ_nonneg i.val)

/-- **Normalized censored restriction is a probability distribution.** For any nonnegative
sequence $\pi : \mathbb{N} \to \mathbb{R}$ with
$\sum_{i : \mathrm{Fin}(\alpha + 1)} \pi(i.\mathrm{val}) > 0$,
`PaperLib.ProbabilityTheory.censoredStationaryDist π α` is a probability distribution on
$\mathrm{Fin}(\alpha + 1)$. -/
theorem isProbDist_censoredStationaryDist {π : ℕ → ℝ} (hπ_nonneg : ∀ k, 0 ≤ π k) {α : ℕ}
    (hS : 0 < ∑ i : Fin (α + 1), π i.val) : IsProbDist (censoredStationaryDist π α) := by
  refine ⟨censoredStationaryDist_nonneg hπ_nonneg α, ?_⟩
  simp_rw [censoredStationaryDist_apply, ← Finset.sum_div]
  exact div_self hS.ne'

private lemma stationary_finite_expansion {Q : ℕ → ℕ → ℝ} (hQ : Kernel.IsStochasticMatrix Q)
    (α : ℕ) {π : ℕ → ℝ} (hπ_nonneg : ∀ k, 0 ≤ π k) (hπ_sum : Summable π)
    (hπ_stat : ∀ v, ∑' u, π u * Q u v = π v) (j : Fin (α + 1)) (N : ℕ) :
    π j.val = (∑ i : Fin (α + 1), π i.val * Q i.val j.val) +
      (∑ m ∈ Finset.range N, ∑ i : Fin (α + 1), π i.val *
        ∑' a : ℕ, Q i.val (α + 1 + a) *
          ∑' b : ℕ, tabooExteriorPow Q α m a b * Q (α + 1 + b) j.val) +
      ∑' a : ℕ, π (α + 1 + a) *
        ∑' b : ℕ, tabooExteriorPow Q α N a b * Q (α + 1 + b) j.val := by
  induction N with
  | zero =>
    have hsplit :=
      sum_add_tsum_split α (summable_mul_of_isStochasticMatrix hQ hπ_nonneg hπ_sum j.val)
    rw [hπ_stat j.val] at hsplit
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, tabooExteriorPow_zero]
    rw [← hsplit]
    congr 1
    refine tsum_congr fun a ↦ ?_
    congr 1
    have hite : (fun b : ℕ ↦ (if a = b then (1 : ℝ) else 0) * Q (α + 1 + b) j.val) =
        fun b : ℕ ↦ if b = a then Q (α + 1 + a) j.val else 0 := by
      ext b
      by_cases hab : a = b
      · subst hab; simp
      · rw [ite_eq_right hab, ite_eq_right (Ne.symm hab), zero_mul]
    rw [hite, tsum_ite_eq]
  | succ N ih =>
    let g : ℕ → ℕ → ℝ := fun m a ↦
      ∑' b : ℕ, tabooExteriorPow Q α m a b * Q (α + 1 + b) j.val
    have hg_nn : ∀ m a, 0 ≤ g m a := fun m a ↦
      tsum_nonneg fun b ↦ mul_nonneg (tabooExteriorPow_nonneg hQ.nonneg α m a b) (hQ.nonneg _ _)
    have hg_le : ∀ m a, g m a ≤ 1 := by
      intro m a
      refine (Summable.tsum_le_tsum (fun b ↦ mul_le_of_le_one_right
        (tabooExteriorPow_nonneg hQ.nonneg α m a b) (hQ.le_one _ _))
        (summable_tabooExteriorPow_mul_entry hQ α m a j.val)
        (summable_tabooExteriorPow hQ α m a)).trans (tsum_tabooExteriorPow_le_one hQ α m a)
    have hpi_exp : ∀ a : ℕ, π (α + 1 + a) =
        (∑ i : Fin (α + 1), π i.val * Q i.val (α + 1 + a)) +
          ∑' c : ℕ, π (α + 1 + c) * Q (α + 1 + c) (α + 1 + a) := by
      intro a
      have hs := sum_add_tsum_split α
        (summable_mul_of_isStochasticMatrix hQ hπ_nonneg hπ_sum (α + 1 + a))
      rw [hπ_stat (α + 1 + a)] at hs
      exact hs.symm
    have hterm_eq : ∀ a : ℕ, π (α + 1 + a) * g N a =
        (∑ i : Fin (α + 1), π i.val * (Q i.val (α + 1 + a) * g N a)) +
          ∑' c : ℕ, π (α + 1 + c) * Q (α + 1 + c) (α + 1 + a) * g N a := by
      intro a
      rw [hpi_exp a, add_mul, Finset.sum_mul, ← tsum_mul_right]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
    have hsum1 : Summable (fun a : ℕ ↦
        ∑ i : Fin (α + 1), π i.val * (Q i.val (α + 1 + a) * g N a)) := by
      refine summable_sum fun i _ ↦ ?_
      refine Summable.of_nonneg_of_le
        (fun a ↦ mul_nonneg (hπ_nonneg i.val) (mul_nonneg (hQ.nonneg _ _) (hg_nn N a)))
        (fun a ↦ mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (hQ.nonneg _ _) (hg_le N a)) (hπ_nonneg i.val))
        ((summable_nat_add_shifted α (hQ.summable i.val)).mul_left (π i.val))
    have hsum2 : Summable (fun a : ℕ ↦
        ∑' c : ℕ, π (α + 1 + c) * Q (α + 1 + c) (α + 1 + a) * g N a) := by
      refine Summable.of_nonneg_of_le (fun a ↦ tsum_nonneg fun c ↦ ?_) (fun a ↦ ?_)
        (summable_nat_add_shifted α hπ_sum)
      · exact mul_nonneg (mul_nonneg (hπ_nonneg _) (hQ.nonneg _ _)) (hg_nn N a)
      · have hle_c : ∀ c : ℕ, π (α + 1 + c) * Q (α + 1 + c) (α + 1 + a) * g N a ≤
            π (α + 1 + c) * Q (α + 1 + c) (α + 1 + a) :=
          fun c ↦ mul_le_of_le_one_right (mul_nonneg (hπ_nonneg _) (hQ.nonneg _ _)) (hg_le N a)
        have hsum_c : Summable (fun c : ℕ ↦ π (α + 1 + c) * Q (α + 1 + c) (α + 1 + a)) :=
          summable_nat_add_shifted α
            (summable_mul_of_isStochasticMatrix hQ hπ_nonneg hπ_sum (α + 1 + a))
        refine (Summable.tsum_le_tsum hle_c (hsum_c.mul_right (g N a)) hsum_c).trans ?_
        have hsplit := sum_add_tsum_split α
          (summable_mul_of_isStochasticMatrix hQ hπ_nonneg hπ_sum (α + 1 + a))
        rw [hπ_stat (α + 1 + a)] at hsplit
        have hA : (0 : ℝ) ≤ ∑ i : Fin (α + 1), π i.val * Q i.val (α + 1 + a) :=
          Finset.sum_nonneg fun i _ ↦ mul_nonneg (hπ_nonneg i.val) (hQ.nonneg i.val (α + 1 + a))
        linarith
    have hrem : ∑' a : ℕ, π (α + 1 + a) * g N a =
        (∑ i : Fin (α + 1), π i.val * ∑' a : ℕ, Q i.val (α + 1 + a) * g N a) +
          ∑' c : ℕ, π (α + 1 + c) * g (N + 1) c := by
      rw [tsum_congr hterm_eq, hsum1.tsum_add hsum2]
      congr 1
      · rw [Summable.tsum_finsetSum fun i _ ↦ Summable.of_nonneg_of_le
          (fun a ↦ mul_nonneg (hπ_nonneg i.val) (mul_nonneg (hQ.nonneg _ _) (hg_nn N a)))
          (fun a ↦ mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right (hQ.nonneg _ _) (hg_le N a)) (hπ_nonneg i.val))
          ((summable_nat_add_shifted α (hQ.summable i.val)).mul_left (π i.val))]
        exact Finset.sum_congr rfl fun i _ ↦ tsum_mul_left
      · let h : ℕ → ℕ → ℝ := fun a c ↦
          π (α + 1 + c) * Q (α + 1 + c) (α + 1 + a) * g N a
        have hh_nn : ∀ a c, 0 ≤ h a c :=
          fun a c ↦ mul_nonneg (mul_nonneg (hπ_nonneg _) (hQ.nonneg _ _)) (hg_nn N a)
        have hh_row : ∀ a, Summable (h a) := fun a ↦
          (summable_nat_add_shifted α
            (summable_mul_of_isStochasticMatrix hQ hπ_nonneg hπ_sum (α + 1 + a))).mul_right
            (g N a)
        obtain ⟨_, _, hcomm1⟩ := tsum_comm_of_nonneg hh_nn hh_row hsum2
        change ∑' a, ∑' c, h a c = ∑' c, π (α + 1 + c) * g (N + 1) c
        rw [← hcomm1]
        refine tsum_congr fun c ↦ ?_
        have hfactor : (fun a : ℕ ↦ h a c) =
            fun a : ℕ ↦ π (α + 1 + c) * (Q (α + 1 + c) (α + 1 + a) * g N a) := by
          ext a; ring
        rw [hfactor, tsum_mul_left]
        congr 1
        let k : ℕ → ℕ → ℝ := fun a b ↦
          Q (α + 1 + c) (α + 1 + a) * (tabooExteriorPow Q α N a b * Q (α + 1 + b) j.val)
        have hk_nn : ∀ a b, 0 ≤ k a b := fun a b ↦
          mul_nonneg (hQ.nonneg _ _)
            (mul_nonneg (tabooExteriorPow_nonneg hQ.nonneg α N a b) (hQ.nonneg _ _))
        have hk_row : ∀ a, Summable (k a) :=
          fun a ↦ (summable_tabooExteriorPow_mul_entry hQ α N a j.val).mul_left _
        have hk_col_sum : Summable (fun a ↦ ∑' b, k a b) := by
          refine Summable.of_nonneg_of_le (fun a ↦ tsum_nonneg (hk_nn a)) (fun a ↦ ?_)
            (summable_nat_add_shifted α (hQ.summable (α + 1 + c)))
          rw [tsum_mul_left]
          exact mul_le_of_le_one_right (hQ.nonneg _ _) (hg_le N a)
        obtain ⟨_, _, hcomm2⟩ := tsum_comm_of_nonneg hk_nn hk_row hk_col_sum
        have hrew : ∀ a, Q (α + 1 + c) (α + 1 + a) * g N a = ∑' b, k a b :=
          fun a ↦ (tsum_mul_left).symm
        simp_rw [hrew]
        change ∑' a, ∑' b, k a b = g (N + 1) c
        rw [← hcomm2]
        refine tsum_congr fun b ↦ ?_
        have hrew2 : (fun a : ℕ ↦ k a b) =
            fun a : ℕ ↦ (Q (α + 1 + c) (α + 1 + a) * tabooExteriorPow Q α N a b) *
              Q (α + 1 + b) j.val := by
          ext a; ring
        rw [hrew2, tsum_mul_right, ← tabooExteriorPow_succ]
    change π j.val = (∑ i : Fin (α + 1), π i.val * Q i.val j.val) +
      (∑ m ∈ Finset.range (N + 1), ∑ i : Fin (α + 1), π i.val *
        ∑' a : ℕ, Q i.val (α + 1 + a) * g m a) +
      ∑' a : ℕ, π (α + 1 + a) * g (N + 1) a
    rw [Finset.sum_range_succ, ← add_assoc, add_assoc _ _ (∑' a, π (α + 1 + a) * g (N + 1) a),
      ← hrem]
    exact ih

/-- **Stationarity of the normalized censored distribution.** If $\pi$ is a stationary
probability distribution for $Q$ with $\sum_{i : \mathrm{Fin}(\alpha + 1)} \pi(i.\mathrm{val}) > 0$
and every exterior state hits $\mathcal{A}$ almost surely, then
`PaperLib.ProbabilityTheory.censoredStationaryDist π α` is stationary for
`PaperLib.ProbabilityTheory.censoredMatrix Q α`. -/
theorem isStationaryMeasure_censoredStationaryDist {Q : ℕ → ℕ → ℝ}
    (hQ : Kernel.IsStochasticMatrix Q) {α : ℕ}
    (hAbs : ∀ a, Tendsto (fun m ↦ ∑' b, tabooExteriorPow Q α m a b) atTop (𝓝 0))
    {π : ℕ → ℝ} (hπ_nonneg : ∀ k, 0 ≤ π k) (hπ_sum : Summable π)
    (hπ_stat : ∀ j, ∑' i, π i * Q i j = π j) :
    IsStationaryMeasure (censoredMatrix Q α) (censoredStationaryDist π α) := by
  rw [isStationaryMeasure_iff]
  ext j
  simp only [Matrix.vecMul, dotProduct]
  change ∑ i : Fin (α + 1), censoredStationaryDist π α i * censoredMatrix Q α i j =
    censoredStationaryDist π α j
  let S : ℝ := ∑ i : Fin (α + 1), π i.val
  have hpi_j : ∑ i : Fin (α + 1), π i.val * censoredMatrix Q α i j = π j.val := by
    let u : ℕ → ℝ := fun m ↦ ∑ i : Fin (α + 1), π i.val *
      ∑' a : ℕ, Q i.val (α + 1 + a) *
        ∑' b : ℕ, tabooExteriorPow Q α m a b * Q (α + 1 + b) j.val
    let R : ℕ → ℝ := fun N ↦ ∑' a : ℕ, π (α + 1 + a) *
      ∑' b : ℕ, tabooExteriorPow Q α N a b * Q (α + 1 + b) j.val
    have hu_nn : ∀ m, 0 ≤ u m := by
      intro m
      refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hπ_nonneg i.val) (tsum_nonneg fun a ↦
        mul_nonneg (hQ.nonneg _ _) (tsum_nonneg fun b ↦
          mul_nonneg (tabooExteriorPow_nonneg hQ.nonneg α m a b) (hQ.nonneg _ _)))
    have hR_nn : ∀ N, 0 ≤ R N := fun N ↦ tsum_nonneg fun a ↦ mul_nonneg (hπ_nonneg _)
      (tsum_nonneg fun b ↦ mul_nonneg (tabooExteriorPow_nonneg hQ.nonneg α N a b) (hQ.nonneg _ _))
    have hu_sum : Summable u := by
      refine summable_of_sum_range_le (c := π j.val) hu_nn fun N ↦ ?_
      have hexp := stationary_finite_expansion hQ α hπ_nonneg hπ_sum hπ_stat j N
      have hA_nn : 0 ≤ ∑ i : Fin (α + 1), π i.val * Q i.val j.val :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hπ_nonneg i.val) (hQ.nonneg i.val j.val)
      linarith [hR_nn N]
    have hR_tendsto : Tendsto R atTop (𝓝 0) := by
      refine tendsto_tsum_nonneg_of_dominated
        (fun N a ↦ mul_nonneg (hπ_nonneg _) (tsum_nonneg fun b ↦
          mul_nonneg (tabooExteriorPow_nonneg hQ.nonneg α N a b) (hQ.nonneg _ _)))
        (fun N a ↦ mul_le_of_le_one_right (hπ_nonneg _) ((Summable.tsum_le_tsum
          (fun b ↦ mul_le_of_le_one_right (tabooExteriorPow_nonneg hQ.nonneg α N a b)
            (hQ.le_one _ _))
          (summable_tabooExteriorPow_mul_entry hQ α N a j.val)
          (summable_tabooExteriorPow hQ α N a)).trans (tsum_tabooExteriorPow_le_one hQ α N a)))
        (summable_nat_add_shifted α hπ_sum)
        (fun a ↦ ?_)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (hAbs a).const_mul (π (α + 1 + a)))
        (fun N ↦ mul_nonneg (hπ_nonneg _) (tsum_nonneg fun b ↦
          mul_nonneg (tabooExteriorPow_nonneg hQ.nonneg α N a b) (hQ.nonneg _ _)))
        (fun N ↦ mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum
          (fun b ↦ mul_le_of_le_one_right (tabooExteriorPow_nonneg hQ.nonneg α N a b)
            (hQ.le_one _ _))
          (summable_tabooExteriorPow_mul_entry hQ α N a j.val)
          (summable_tabooExteriorPow hQ α N a)) (hπ_nonneg _))
    have hlim_rhs : Tendsto (fun N : ℕ ↦
        (∑ i : Fin (α + 1), π i.val * Q i.val j.val) + (∑ m ∈ Finset.range N, u m) + R N)
        atTop (𝓝 ((∑ i : Fin (α + 1), π i.val * Q i.val j.val) + (∑' m : ℕ, u m) + 0)) :=
      (tendsto_const_nhds.add hu_sum.hasSum.tendsto_sum_nat).add hR_tendsto
    have hconst : (fun N : ℕ ↦
        (∑ i : Fin (α + 1), π i.val * Q i.val j.val) + (∑ m ∈ Finset.range N, u m) + R N) =
        fun _ ↦ π j.val :=
      funext fun N ↦ (stationary_finite_expansion hQ α hπ_nonneg hπ_sum hπ_stat j N).symm
    rw [hconst] at hlim_rhs
    have hsum_eq : π j.val = (∑ i : Fin (α + 1), π i.val * Q i.val j.val) + ∑' m : ℕ, u m := by
      simpa using tendsto_nhds_unique tendsto_const_nhds hlim_rhs
    have hu_swap : ∑' m : ℕ, u m = ∑ i : Fin (α + 1),
        π i.val * ∑' a : ℕ, Q i.val (α + 1 + a) * exteriorFirstReturn Q α a j := by
      have hu_i : ∀ i : Fin (α + 1), Summable (fun m : ℕ ↦ π i.val *
          ∑' a : ℕ, Q i.val (α + 1 + a) *
            ∑' b : ℕ, tabooExteriorPow Q α m a b * Q (α + 1 + b) j.val) := by
        intro i
        refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (hπ_nonneg i.val) (tsum_nonneg fun a ↦
          mul_nonneg (hQ.nonneg _ _) (tsum_nonneg fun b ↦
            mul_nonneg (tabooExteriorPow_nonneg hQ.nonneg α m a b) (hQ.nonneg _ _))))
          (fun m ↦ Finset.single_le_sum
            (f := fun i' : Fin (α + 1) ↦ π i'.val * ∑' a : ℕ, Q i'.val (α + 1 + a) *
              ∑' b : ℕ, tabooExteriorPow Q α m a b * Q (α + 1 + b) j.val)
            (fun i' _ ↦ mul_nonneg (hπ_nonneg i'.val)
              (tsum_nonneg fun a ↦ mul_nonneg (hQ.nonneg _ _) (tsum_nonneg fun b ↦
                mul_nonneg (tabooExteriorPow_nonneg hQ.nonneg α m a b) (hQ.nonneg _ _))))
            (Finset.mem_univ i)) hu_sum
      dsimp only [u]
      rw [Summable.tsum_finsetSum (f := fun (i : Fin (α + 1)) (m : ℕ) ↦ π i.val *
        ∑' a : ℕ, Q i.val (α + 1 + a) *
          ∑' b : ℕ, tabooExteriorPow Q α m a b * Q (α + 1 + b) j.val) fun i _ ↦ hu_i i]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [tsum_mul_left]
      congr 1
      let f : ℕ → ℕ → ℝ := fun m a ↦
        Q i.val (α + 1 + a) * ∑' b : ℕ, tabooExteriorPow Q α m a b * Q (α + 1 + b) j.val
      have hf_nn : ∀ m a, 0 ≤ f m a := fun m a ↦ mul_nonneg (hQ.nonneg _ _)
        (tsum_nonneg fun b ↦ mul_nonneg (tabooExteriorPow_nonneg hQ.nonneg α m a b) (hQ.nonneg _ _))
      have hf_row : ∀ m, Summable (f m) := by
        intro m
        refine Summable.of_nonneg_of_le (hf_nn m) (fun a ↦ mul_le_of_le_one_right (hQ.nonneg _ _)
          ((Summable.tsum_le_tsum (fun b ↦ mul_le_of_le_one_right
            (tabooExteriorPow_nonneg hQ.nonneg α m a b) (hQ.le_one _ _))
            (summable_tabooExteriorPow_mul_entry hQ α m a j.val)
            (summable_tabooExteriorPow hQ α m a)).trans (tsum_tabooExteriorPow_le_one hQ α m a)))
          (summable_nat_add_shifted α (hQ.summable i.val))
      have hf_col_sum : Summable (fun m ↦ ∑' a, f m a) := by
        refine summable_of_sum_range_le (c := 1) (fun m ↦ tsum_nonneg (hf_nn m)) fun N ↦ ?_
        have hdecomp_a : ∀ a : ℕ, ∑ m ∈ Finset.range N, f m a ≤ Q i.val (α + 1 + a) := by
          intro a
          rw [← Finset.mul_sum]
          refine mul_le_of_le_one_right (hQ.nonneg _ _) ?_
          have hd := tabooExteriorPow_path_decomposition hQ α N a
          have htail : 0 ≤ ∑' b : ℕ, tabooExteriorPow Q α N a b :=
            tsum_nonneg fun b ↦ tabooExteriorPow_nonneg hQ.nonneg α N a b
          have hle_j : ∑ m ∈ Finset.range N,
              ∑' b : ℕ, tabooExteriorPow Q α m a b * Q (α + 1 + b) j.val ≤
              ∑ m ∈ Finset.range N, ∑ j' : Fin (α + 1),
                ∑' b : ℕ, tabooExteriorPow Q α m a b * Q (α + 1 + b) j'.val :=
            Finset.sum_le_sum fun m _ ↦ Finset.single_le_sum
              (f := fun j' : Fin (α + 1) ↦
                ∑' b : ℕ, tabooExteriorPow Q α m a b * Q (α + 1 + b) j'.val)
              (fun j' _ ↦ tsum_nonneg fun b ↦
                mul_nonneg (tabooExteriorPow_nonneg hQ.nonneg α m a b) (hQ.nonneg _ _))
              (Finset.mem_univ j)
          linarith
        rw [← Summable.tsum_finsetSum fun m _ ↦ hf_row m]
        refine (Summable.tsum_le_tsum hdecomp_a
          (summable_sum fun m _ ↦ hf_row m)
          (summable_nat_add_shifted α (hQ.summable i.val))).trans ?_
        have hs := sum_add_tsum_split α (hQ.summable i.val)
        rw [hQ.tsum_eq_one i.val] at hs
        have hA : (0 : ℝ) ≤ ∑ j' : Fin (α + 1), Q i.val j'.val :=
          Finset.sum_nonneg fun j' _ ↦ hQ.nonneg i.val j'.val
        linarith
      obtain ⟨_, _, hcomm⟩ := tsum_comm_of_nonneg hf_nn hf_row hf_col_sum
      change ∑' m, ∑' a, f m a = ∑' a, Q i.val (α + 1 + a) * exteriorFirstReturn Q α a j
      rw [← hcomm]
      exact tsum_congr fun a ↦ tsum_mul_left
    simp_rw [censoredMatrix_apply, mul_add, Finset.sum_add_distrib]
    rw [← hu_swap, ← hsum_eq]
  simp_rw [censoredStationaryDist_apply, div_mul_eq_mul_div, ← Finset.sum_div]
  exact congrArg (· / S) hpi_j

end CensoredStationary

/-! ### 4. Irreducibility Specialization -/

section IrreducibleSpecialization

private def tabooPathEvent (α m b : ℕ) : Set (ℕ → ℕ) :=
  {ω | (∀ i : Fin (m + 1), α < ω i.1) ∧ ω m = α + 1 + b}

private def stayExteriorEvent (α m : ℕ) : Set (ℕ → ℕ) :=
  {ω | ∀ i : Fin (m + 1), α < ω i.1}

private lemma measurableSet_stayExteriorEvent (α m : ℕ) :
    MeasurableSet (stayExteriorEvent α m) := by
  have heq : stayExteriorEvent α m =
      ⋂ i : Fin (m + 1), (fun ω : ℕ → ℕ ↦ ω i.1) ⁻¹' {y : ℕ | α < y} := by
    ext ω; simp [stayExteriorEvent]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    MeasurableSet.of_discrete.preimage (measurable_pi_apply i.1)

private lemma measurableSet_tabooPathEvent (α m b : ℕ) :
    MeasurableSet (tabooPathEvent α m b) := by
  have heq : tabooPathEvent α m b =
      stayExteriorEvent α m ∩ (fun ω : ℕ → ℕ ↦ ω m) ⁻¹' {α + 1 + b} := by
    ext ω; simp [tabooPathEvent, stayExteriorEvent]
  rw [heq]
  exact (measurableSet_stayExteriorEvent α m).inter
    ((measurableSet_singleton _).preimage (measurable_pi_apply m))

private lemma pathLaw_tabooPathEvent_eq {Q : ℕ → ℕ → ℝ} (hQ : Kernel.IsStochasticMatrix Q)
    (α m a b : ℕ) :
    Kernel.pathLaw Q (α + 1 + a) (tabooPathEvent α m b) =
      ENNReal.ofReal (tabooExteriorPow Q α m a b) := by
  classical
  let κ := Kernel.transitionKernelOfMatrix Q
  let _ := Kernel.isMarkovKernel_transitionKernelOfMatrix hQ
  rw [Kernel.pathLaw_eq_markovChainLaw hQ]
  induction m generalizing b with
  | zero =>
    have hev : tabooPathEvent α 0 b = {ω : ℕ → ℕ | ω 0 = α + 1 + b} := by
      ext ω
      simp only [tabooPathEvent, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      intro h0 i
      fin_cases i
      dsimp
      omega
    rw [hev, ← Kernel.pathLaw_eq_markovChainLaw hQ,
      Kernel.pathLaw_apply_coord_zero hQ (α + 1 + a) (α + 1 + b), tabooExteriorPow_zero]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : α + 1 + a ≠ α + 1 + b := by omega
      rw [ite_eq_right hab, ite_eq_right hne]
      simp
  | succ m ih =>
    let p : (ℕ → ℕ) → (Fin (m + 1) → ℕ) := fun ω i ↦ ω i.1
    let q : (ℕ → ℕ) → (Fin (m + 1) → ℕ) × ℕ := fun ω ↦ (p ω, ω (m + 1))
    let S : ℕ → Set (Fin (m + 1) → ℕ) :=
      fun c ↦ {w | (∀ i, α < w i) ∧ w (Fin.last m) = α + 1 + c}
    let T : Set ((Fin (m + 1) → ℕ) × ℕ) :=
      {x | (∀ i, α < x.1 i) ∧ x.2 = α + 1 + b}
    have hp : Measurable p := by fun_prop
    have hq : Measurable q := by fun_prop
    have hS_meas : ∀ c, MeasurableSet (S c) := fun c ↦ (Set.to_countable _).measurableSet
    have hT_meas : MeasurableSet T := (Set.to_countable _).measurableSet
    have hpre_B : ∀ c, p ⁻¹' S c = tabooPathEvent α m c := by
      intro c; ext ω
      simp [p, S, tabooPathEvent, Fin.val_last]
    have hpre_T : q ⁻¹' T = tabooPathEvent α (m + 1) b := by
      ext ω
      simp only [q, p, T, tabooPathEvent, Set.mem_preimage, Set.mem_ofPred_eq,
        Fin.forall_fin_succ', Fin.val_castSucc, Fin.val_last]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, by omega⟩, h2⟩
      · rintro ⟨⟨h1, _⟩, h2⟩
        exact ⟨h1, h2⟩
    let μ := markovChainLaw (Measure.dirac (α + 1 + a)) κ
    let μm := μ.map p
    rw [← hpre_T, ← Measure.map_apply hq hT_meas, markovChainLaw_map_prefix_succ_eq_compProd,
      Measure.compProd_apply hT_meas]
    have hsec : ∀ w : Fin (m + 1) → ℕ,
        ((Kernel.transitionKernelOfMatrix Q).comap
          (fun w' : Fin (m + 1) → ℕ ↦ w' (Fin.last m)) (measurable_pi_apply _)) w
          (Prod.mk w ⁻¹' T) =
          ∑' c : ℕ, (S c).indicator (fun _ ↦ ENNReal.ofReal (Q (α + 1 + c) (α + 1 + b))) w := by
      intro w
      rw [Kernel.comap_apply]
      by_cases hw : ∀ i, α < w i
      · have hset : Prod.mk w ⁻¹' T = {α + 1 + b} := by
          ext y; simp [T, hw]
        rw [hset, Kernel.transitionKernelOfMatrix_apply_singleton]
        set c₀ := w (Fin.last m) - (α + 1)
        have hc₀ : w (Fin.last m) = α + 1 + c₀ := by
          have := hw (Fin.last m); omega
        have htsum : (fun c : ℕ ↦
            (S c).indicator (fun _ ↦ ENNReal.ofReal (Q (α + 1 + c) (α + 1 + b))) w) =
            fun c : ℕ ↦ if c = c₀ then ENNReal.ofReal (Q (α + 1 + c₀) (α + 1 + b)) else 0 := by
          ext c
          rcases eq_or_ne c c₀ with rfl | hc
          · have hwS : w ∈ S c₀ := ⟨hw, hc₀⟩
            simp [Set.indicator_of_mem hwS]
          · have hwS : w ∉ S c := by
              rintro ⟨_, hlast⟩
              have : c = c₀ := by omega
              exact hc this
            simp [Set.indicator_of_notMem hwS, hc]
        rw [htsum, tsum_ite_eq, ← hc₀]
      · have hset : Prod.mk w ⁻¹' T = ∅ := by
          ext y; simp [T, hw]
        rw [hset, measure_empty]
        symm
        refine tsum_eq_zero_iff.mpr fun c ↦ ?_
        have hwS : w ∉ S c := fun ⟨h, _⟩ ↦ hw h
        rw [Set.indicator_of_notMem hwS]
    simp_rw [hsec]
    rw [lintegral_tsum fun c ↦ (measurable_const.indicator (hS_meas c)).aemeasurable]
    have hterm : ∀ c : ℕ,
        ∫⁻ w, (S c).indicator (fun _ ↦ ENNReal.ofReal (Q (α + 1 + c) (α + 1 + b))) w ∂μm =
          ENNReal.ofReal (tabooExteriorPow Q α m a c * Q (α + 1 + c) (α + 1 + b)) := by
      intro c
      rw [lintegral_indicator_const (hS_meas c), mul_comm,
        Measure.map_apply hp (hS_meas c), hpre_B c, ih c,
        ENNReal.ofReal_mul (tabooExteriorPow_nonneg hQ.nonneg α m a c)]
    rw [tsum_congr hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun c ↦ mul_nonneg (tabooExteriorPow_nonneg hQ.nonneg α m a c) (hQ.nonneg _ _))
      (summable_tabooExteriorPow_mul_entry hQ α m a (α + 1 + b)),
      tabooExteriorPow_succ_right hQ α m a b]

private lemma pathLaw_stayExteriorEvent_eq {Q : ℕ → ℕ → ℝ} (hQ : Kernel.IsStochasticMatrix Q)
    (α m a : ℕ) :
    Kernel.pathLaw Q (α + 1 + a) (stayExteriorEvent α m) =
      ENNReal.ofReal (∑' b : ℕ, tabooExteriorPow Q α m a b) := by
  have hunion : stayExteriorEvent α m = ⋃ b : ℕ, tabooPathEvent α m b := by
    ext ω
    simp only [stayExteriorEvent, tabooPathEvent, Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨fun h ↦ ⟨ω m - (α + 1), h, ?_⟩, fun ⟨_, h, _⟩ ↦ h⟩
    have hm := h (Fin.last m)
    simp only [Fin.val_last] at hm
    omega
  have hdisj : Pairwise fun b₁ b₂ ↦ Disjoint (tabooPathEvent α m b₁) (tabooPathEvent α m b₂) := by
    intro b₁ b₂ hne
    rw [Set.disjoint_left]
    intro ω h1 h2
    have h1m : ω m = α + 1 + b₁ := h1.2
    have h2m : ω m = α + 1 + b₂ := h2.2
    exact hne (by omega)
  rw [hunion, measure_iUnion hdisj (measurableSet_tabooPathEvent α m)]
  simp_rw [pathLaw_tabooPathEvent_eq hQ α m a]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun b ↦ tabooExteriorPow_nonneg hQ.nonneg α m a b)
    (summable_tabooExteriorPow hQ α m a)).symm

/-- **Automatic positive truncation mass and exterior absorption for irreducible chains.**
If $Q$ is row-stochastic on $\mathbb{N}$ with irreducible transition kernel
`Kernel.transitionKernelOfMatrix Q` and admits a stationary probability distribution $\pi$, then for
every $\alpha \in \mathbb{N}$:
1. $\sum_{i : \mathrm{Fin}(\alpha + 1)} \pi(i.\mathrm{val}) > 0$, and
2. $\lim_{m \to \infty} \sum_{b = 0}^{\infty} Q_{\mathcal{B},\mathcal{B}}^{(m)}(a, b) = 0$ for every
   $a \in \mathbb{N}$. -/
theorem exists_pos_sum_and_tendsto_tabooExteriorPow_of_isIrreducible {Q : ℕ → ℕ → ℝ}
    (hQ : Kernel.IsStochasticMatrix Q)
    (hIrr : Kernel.IsIrreducible Measure.count (Kernel.transitionKernelOfMatrix Q))
    {π : ℕ → ℝ} (hπ_nonneg : ∀ k, 0 ≤ π k) (hπ_sum : Summable π)
    (hπ_one : ∑' k, π k = 1) (hπ_stat : ∀ j, ∑' i, π i * Q i j = π j) (α : ℕ) :
    (0 < ∑ i : Fin (α + 1), π i.val) ∧
      ∀ a, Tendsto (fun m ↦ ∑' b, tabooExteriorPow Q α m a b) atTop (𝓝 0) := by
  classical
  let κ := Kernel.transitionKernelOfMatrix Q
  let _ := Kernel.isMarkovKernel_transitionKernelOfMatrix hQ
  let _ := hIrr
  let μπ : Measure ℕ := Measure.sum fun k : ℕ ↦ ENNReal.ofReal (π k) • Measure.dirac k
  have hμπ_sing : ∀ k : ℕ, μπ {k} = ENNReal.ofReal (π k) := by
    intro k
    rw [Measure.sum_apply _ (measurableSet_singleton k)]
    have hterm : (fun m : ℕ ↦ (ENNReal.ofReal (π m) • Measure.dirac m) {k}) =
        fun m : ℕ ↦ if m = k then ENNReal.ofReal (π k) else 0 := by
      ext m
      by_cases hm : m = k
      · subst hm; simp
      · simp [Measure.dirac_apply' _ (measurableSet_singleton k), hm]
    rw [hterm, tsum_ite_eq]
  have hμπ_prob : IsProbabilityMeasure μπ := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hπ_nonneg hπ_sum, hπ_one, ENNReal.ofReal_one]
  have hμπ_inv : κ.Invariant μπ := by
    rw [Kernel.invariant_iff_singleton]
    intro j
    simp_rw [κ, hμπ_sing, Kernel.transitionKernelOfMatrix_apply_singleton]
    have hmul : ∀ i : ℕ,
        ENNReal.ofReal (π i) * ENNReal.ofReal (Q i j) = ENNReal.ofReal (π i * Q i j) :=
      fun i ↦ (ENNReal.ofReal_mul (hπ_nonneg i)).symm
    simp_rw [hmul]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (hπ_nonneg i) (hQ.nonneg i j))
      (summable_mul_of_isStochasticMatrix hQ hπ_nonneg hπ_sum j), hπ_stat j]
  have hpos0 : 0 < π 0 := by
    have h0 := Kernel.Invariant.apply_singleton_pos_of_isIrreducible hμπ_inv 0
    rw [hμπ_sing 0] at h0
    exact ENNReal.ofReal_pos.mp h0
  have hS_pos : 0 < ∑ i : Fin (α + 1), π i.val := by
    refine lt_of_lt_of_le hpos0 ?_
    exact Finset.single_le_sum (fun i _ ↦ hπ_nonneg i.val) (Finset.mem_univ (0 : Fin (α + 1)))
  refine ⟨hS_pos, fun a ↦ ?_⟩
  have hrec0 : κ.IsRecurrent 0 :=
    (Kernel.Invariant.isPositiveRecurrent_of_isIrreducible hμπ_inv 0).isRecurrent
  have hae : ∀ᵐ ω ∂Kernel.pathLaw Q (α + 1 + a),
      hittingAfter (fun n ω ↦ ω n) {0} 0 ω ≠ ⊤ := by
    rw [Kernel.pathLaw_eq_markovChainLaw hQ]
    exact hrec0.ae_hittingAfter_ne_top_of_isIrreducible (Measure.dirac (α + 1 + a)) 0
  have hnull_hit : Kernel.pathLaw Q (α + 1 + a)
      {ω : ℕ → ℕ | hittingAfter (fun n ω ↦ ω n) {0} 0 ω = ⊤} = 0 := by
    have hset : {ω : ℕ → ℕ | ¬ hittingAfter (fun n ω ↦ ω n) {0} 0 ω ≠ ⊤} =
        {ω : ℕ → ℕ | hittingAfter (fun n ω ↦ ω n) {0} 0 ω = ⊤} := by
      ext ω; simp
    rw [← hset]
    exact ae_iff.mp hae
  have hsub : (⋂ m : ℕ, stayExteriorEvent α m) ⊆
      {ω : ℕ → ℕ | hittingAfter (fun n ω ↦ ω n) {0} 0 ω = ⊤} := by
    intro ω hω
    rw [Set.mem_iInter] at hω
    simp only [Set.mem_ofPred_eq, hittingAfter_eq_top_iff, Nat.zero_le, Set.mem_singleton_iff,
      true_implies]
    intro n
    have hn := hω n (Fin.last n)
    simp only [Fin.val_last] at hn
    omega
  have hnull_inter : Kernel.pathLaw Q (α + 1 + a) (⋂ m : ℕ, stayExteriorEvent α m) = 0 :=
    measure_mono_null hsub hnull_hit
  have hanti : Antitone (stayExteriorEvent α) := by
    intro m n hmn ω hω i
    exact hω ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ hmn)⟩
  have hne_top : Kernel.pathLaw Q (α + 1 + a) (stayExteriorEvent α 0) ≠ ∞ := by
    let _ := Kernel.isProbabilityMeasure_pathLaw hQ (α + 1 + a)
    exact measure_ne_top _ _
  have hlim_enn : Tendsto (fun m ↦ ENNReal.ofReal (∑' b : ℕ, tabooExteriorPow Q α m a b))
      atTop (𝓝 0) := by
    simp_rw [← pathLaw_stayExteriorEvent_eq hQ α _ a]
    rw [← hnull_inter]
    exact tendsto_measure_iInter_atTop
      (fun m ↦ (measurableSet_stayExteriorEvent α m).nullMeasurableSet) hanti ⟨0, hne_top⟩
  have hlim_real : Tendsto
      (fun m ↦ (ENNReal.ofReal (∑' b : ℕ, tabooExteriorPow Q α m a b)).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim_enn
  have htoReal : (fun m : ℕ ↦ (ENNReal.ofReal (∑' b : ℕ, tabooExteriorPow Q α m a b)).toReal) =
      fun m : ℕ ↦ ∑' b : ℕ, tabooExteriorPow Q α m a b := by
    ext m
    exact ENNReal.toReal_ofReal
      (tsum_nonneg fun b ↦ tabooExteriorPow_nonneg hQ.nonneg α m a b)
  rwa [htoReal] at hlim_real

/-- For an irreducible row-stochastic matrix $Q$ on $\mathbb{N}$ admitting a stationary probability
distribution, `PaperLib.ProbabilityTheory.censoredMatrix Q α` is automatically row-stochastic for
every $\alpha \in \mathbb{N}$. -/
theorem isStochasticMatrix_censoredMatrix_of_isIrreducible {Q : ℕ → ℕ → ℝ}
    (hQ : Kernel.IsStochasticMatrix Q)
    (hIrr : Kernel.IsIrreducible Measure.count (Kernel.transitionKernelOfMatrix Q))
    {π : ℕ → ℝ} (hπ_nonneg : ∀ k, 0 ≤ π k) (hπ_sum : Summable π)
    (hπ_one : ∑' k, π k = 1) (hπ_stat : ∀ j, ∑' i, π i * Q i j = π j) (α : ℕ) :
    IsStochasticMatrix (censoredMatrix Q α) :=
  isStochasticMatrix_censoredMatrix hQ
    (exists_pos_sum_and_tendsto_tabooExteriorPow_of_isIrreducible
      hQ hIrr hπ_nonneg hπ_sum hπ_one hπ_stat α).2

/-- For an irreducible row-stochastic matrix $Q$ on $\mathbb{N}$ admitting a stationary
probability distribution $\pi$, `PaperLib.ProbabilityTheory.censoredStationaryDist π α` is
automatically a probability distribution on $\mathrm{Fin}(\alpha + 1)$ for every
$\alpha \in \mathbb{N}$. -/
theorem isProbDist_censoredStationaryDist_of_isIrreducible {Q : ℕ → ℕ → ℝ}
    (hQ : Kernel.IsStochasticMatrix Q)
    (hIrr : Kernel.IsIrreducible Measure.count (Kernel.transitionKernelOfMatrix Q))
    {π : ℕ → ℝ} (hπ_nonneg : ∀ k, 0 ≤ π k) (hπ_sum : Summable π)
    (hπ_one : ∑' k, π k = 1) (hπ_stat : ∀ j, ∑' i, π i * Q i j = π j) (α : ℕ) :
    IsProbDist (censoredStationaryDist π α) :=
  isProbDist_censoredStationaryDist hπ_nonneg
    (exists_pos_sum_and_tendsto_tabooExteriorPow_of_isIrreducible
      hQ hIrr hπ_nonneg hπ_sum hπ_one hπ_stat α).1

/-- For an irreducible row-stochastic matrix $Q$ on $\mathbb{N}$ admitting a stationary probability
distribution $\pi$, `PaperLib.ProbabilityTheory.censoredStationaryDist π α` is automatically a
stationary probability distribution for `PaperLib.ProbabilityTheory.censoredMatrix Q α` for every
$\alpha \in \mathbb{N}$. -/
theorem isStationaryMeasure_censoredStationaryDist_of_isIrreducible {Q : ℕ → ℕ → ℝ}
    (hQ : Kernel.IsStochasticMatrix Q)
    (hIrr : Kernel.IsIrreducible Measure.count (Kernel.transitionKernelOfMatrix Q))
    {π : ℕ → ℝ} (hπ_nonneg : ∀ k, 0 ≤ π k) (hπ_sum : Summable π)
    (hπ_one : ∑' k, π k = 1) (hπ_stat : ∀ j, ∑' i, π i * Q i j = π j) (α : ℕ) :
    IsStationaryMeasure (censoredMatrix Q α) (censoredStationaryDist π α) :=
  isStationaryMeasure_censoredStationaryDist hQ
    (exists_pos_sum_and_tendsto_tabooExteriorPow_of_isIrreducible
      hQ hIrr hπ_nonneg hπ_sum hπ_one hπ_stat α).2
    hπ_nonneg hπ_sum hπ_stat

end IrreducibleSpecialization

/-! ### 5. $\ell_1$ Optimality of the Censored Stationary Distribution -/

section L1Optimality

/-- **Universal $\ell_1$ truncation lower bound.** For any summable sequence $\pi : \mathbb{N} \to
\mathbb{R}$ with $\sum_{k = 0}^{\infty} \pi_k = 1$ and any finite probability distribution
$\tilde{\pi}$ on $\mathrm{Fin}(\alpha + 1)$,
$$\ell_1(\alpha; \tilde{\pi}) \ge 2 \left(1 -
\sum_{k : \mathrm{Fin}(\alpha + 1)} \pi(k.\mathrm{val})\right).$$ -/
theorem two_mul_tail_le_truncationL1Error {π : ℕ → ℝ} (hπ_sum : Summable π)
    (hπ_one : ∑' k, π k = 1) (α : ℕ) {πTilde : Fin (α + 1) → ℝ}
    (hπTilde : IsProbDist πTilde) :
    2 * (1 - ∑ k : Fin (α + 1), π k.val) ≤ truncationL1Error π α πTilde := by
  rw [truncationL1Error_apply]
  have hhead : 1 - ∑ k : Fin (α + 1), π k.val ≤ ∑ k : Fin (α + 1), |πTilde k - π k.val| := by
    calc 1 - ∑ k : Fin (α + 1), π k.val
        = (∑ k : Fin (α + 1), πTilde k) - ∑ k : Fin (α + 1), π k.val := by
          rw [hπTilde.sum_eq_one]
      _ = ∑ k : Fin (α + 1), (πTilde k - π k.val) := (Finset.sum_sub_distrib _ _).symm
      _ ≤ ∑ k : Fin (α + 1), |πTilde k - π k.val| :=
          Finset.sum_le_sum fun k _ ↦ le_abs_self _
  have htail : ∑' k : ℕ, π (α + 1 + k) = 1 - ∑ k : Fin (α + 1), π k.val := by
    have hsplit := sum_add_tsum_split α hπ_sum
    rw [hπ_one] at hsplit
    exact eq_sub_of_add_eq' hsplit
  linarith

/-- **Exact $\ell_1$ optimality of the censored stationary distribution.** When $\pi$ is a
probability distribution on $\mathbb{N}$ with
$\sum_{i : \mathrm{Fin}(\alpha + 1)} \pi(i.\mathrm{val}) > 0$,
`PaperLib.ProbabilityTheory.censoredStationaryDist π α` achieves equality in the $\ell_1$
truncation bound:
$$\ell_1(\alpha; \pi^{(\alpha)}) = 2 \left(1 -
\sum_{k : \mathrm{Fin}(\alpha + 1)} \pi(k.\mathrm{val})\right).$$ -/
theorem truncationL1Error_censoredStationaryDist {π : ℕ → ℝ} (hπ_nonneg : ∀ k, 0 ≤ π k)
    (hπ_sum : Summable π) (hπ_one : ∑' k, π k = 1) (α : ℕ)
    (hS : 0 < ∑ i : Fin (α + 1), π i.val) :
    truncationL1Error π α (censoredStationaryDist π α) =
      2 * (1 - ∑ k : Fin (α + 1), π k.val) := by
  rw [truncationL1Error_apply]
  set S : ℝ := ∑ i : Fin (α + 1), π i.val
  have htail : ∑' k : ℕ, π (α + 1 + k) = 1 - S := by
    have hsplit := sum_add_tsum_split α hπ_sum
    rw [hπ_one] at hsplit
    exact eq_sub_of_add_eq' hsplit
  have htail_nn : 0 ≤ 1 - S := by
    rw [← htail]
    exact tsum_nonneg fun k ↦ hπ_nonneg (α + 1 + k)
  have habs_eq : ∀ k : Fin (α + 1),
      |censoredStationaryDist π α k - π k.val| = censoredStationaryDist π α k - π k.val := by
    intro k
    rw [censoredStationaryDist_apply]
    have hdiff : π k.val / S - π k.val = π k.val * (1 - S) / S := by
      field_simp [hS.ne']
    rw [abs_of_nonneg (hdiff ▸ div_nonneg (mul_nonneg (hπ_nonneg k.val) htail_nn) hS.le)]
  simp_rw [habs_eq]
  rw [Finset.sum_sub_distrib, (isProbDist_censoredStationaryDist hπ_nonneg hS).sum_eq_one, htail]
  ring

end L1Optimality

/-! ### 6. Infinite-State Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness: the i.i.d. $\mathrm{Geom}(1/2)$ reset matrix on $\mathbb{N}$,
$Q_{\mathrm{geom}}(i, j) = (1 / 2)^{j + 1}$. -/
@[expose] noncomputable def geomResetMatrix : ℕ → ℕ → ℝ := fun _ j ↦ (1 / 2 : ℝ) ^ (j + 1)

/-- The geometric distribution $\pi_k = (1 / 2)^{k + 1}$ on $\mathbb{N}$. -/
@[expose] noncomputable def geomResetDist : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)

lemma summable_geomResetDist : Summable geomResetDist := by
  have h : geomResetDist = fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
    ext k; simp [geomResetDist, pow_succ']
  rw [h]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

lemma tsum_geomResetDist : ∑' k : ℕ, geomResetDist k = 1 := by
  have h : geomResetDist = fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
    ext k; simp [geomResetDist, pow_succ']
  rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- `PaperLib.ProbabilityTheory.geomResetMatrix` is a row-stochastic matrix on $\mathbb{N}$. -/
lemma isStochasticMatrix_geomResetMatrix : Kernel.IsStochasticMatrix geomResetMatrix :=
  ⟨fun _ j ↦ by unfold geomResetMatrix; positivity,
    fun _ ↦ ⟨summable_geomResetDist, tsum_geomResetDist⟩⟩

/-- `Kernel.transitionKernelOfMatrix PaperLib.ProbabilityTheory.geomResetMatrix` is irreducible
with respect to `Measure.count`. -/
lemma isIrreducible_geomResetMatrix :
    Kernel.IsIrreducible Measure.count (Kernel.transitionKernelOfMatrix geomResetMatrix) := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  intro x y
  refine Kernel.reaches_of_pos ?_
  rw [Kernel.transitionKernelOfMatrix_apply_singleton]
  exact ENNReal.ofReal_pos.mpr (by unfold geomResetMatrix; positivity)

/-- `PaperLib.ProbabilityTheory.geomResetDist` is stationary for
`PaperLib.ProbabilityTheory.geomResetMatrix`. -/
lemma isStationary_geomResetDist (j : ℕ) :
    ∑' i : ℕ, geomResetDist i * geomResetMatrix i j = geomResetDist j := by
  have h : (fun i : ℕ ↦ geomResetDist i * geomResetMatrix i j) =
      fun i : ℕ ↦ geomResetDist i * geomResetDist j := rfl
  rw [h, tsum_mul_right, tsum_geomResetDist, one_mul]

/-- Joint witness on $\mathbb{N}$: for every $\alpha \in \mathbb{N}$,
`PaperLib.ProbabilityTheory.censoredMatrix PaperLib.ProbabilityTheory.geomResetMatrix α` is
row-stochastic,
`PaperLib.ProbabilityTheory.censoredStationaryDist PaperLib.ProbabilityTheory.geomResetDist α` is
its stationary probability distribution, and the $\ell_1$ optimality equality holds. -/
lemma isStationaryMeasure_censoredMatrix_geomResetMatrix (α : ℕ) :
    IsStochasticMatrix (censoredMatrix geomResetMatrix α) ∧
      IsProbDist (censoredStationaryDist geomResetDist α) ∧
      IsStationaryMeasure (censoredMatrix geomResetMatrix α)
        (censoredStationaryDist geomResetDist α) ∧
      truncationL1Error geomResetDist α (censoredStationaryDist geomResetDist α) =
        2 * (1 - ∑ k : Fin (α + 1), geomResetDist k.val) := by
  have hnonneg : ∀ k, 0 ≤ geomResetDist k := fun k ↦ by unfold geomResetDist; positivity
  obtain ⟨hS, _⟩ := exists_pos_sum_and_tendsto_tabooExteriorPow_of_isIrreducible
    isStochasticMatrix_geomResetMatrix isIrreducible_geomResetMatrix
    hnonneg summable_geomResetDist tsum_geomResetDist isStationary_geomResetDist α
  exact ⟨isStochasticMatrix_censoredMatrix_of_isIrreducible
      isStochasticMatrix_geomResetMatrix isIrreducible_geomResetMatrix
      hnonneg summable_geomResetDist tsum_geomResetDist isStationary_geomResetDist α,
    isProbDist_censoredStationaryDist hnonneg hS,
    isStationaryMeasure_censoredStationaryDist_of_isIrreducible
      isStochasticMatrix_geomResetMatrix isIrreducible_geomResetMatrix
      hnonneg summable_geomResetDist tsum_geomResetDist isStationary_geomResetDist α,
    truncationL1Error_censoredStationaryDist
      hnonneg summable_geomResetDist tsum_geomResetDist α hS⟩

/-- Sharpness counterexample witness: the deterministic right-shift matrix on $\mathbb{N}$,
$Q_{\mathrm{shift}}(i, j) = \delta_{j, i + 1}$. -/
@[expose] def rightShiftNat : ℕ → ℕ → ℝ := fun i j ↦ if j = i + 1 then 1 else 0

/-- `PaperLib.ProbabilityTheory.rightShiftNat` is a row-stochastic matrix on $\mathbb{N}$. -/
lemma isStochasticMatrix_rightShiftNat : Kernel.IsStochasticMatrix rightShiftNat := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · unfold rightShiftNat; split_ifs <;> positivity
  · have hsum : Summable (rightShiftNat i) :=
      summable_of_ne_finset_zero (s := {i + 1}) fun j hj ↦ by
        rw [rightShiftNat, ite_eq_right (fun h ↦ hj (by simp [h]))]
    refine ⟨hsum, ?_⟩
    rw [tsum_eq_single (i + 1) fun j hj ↦ by rw [rightShiftNat, ite_eq_right hj]]
    simp [rightShiftNat]

lemma tabooExteriorPow_rightShiftNat (α m a b : ℕ) :
    tabooExteriorPow rightShiftNat α m a b = if b = a + m then 1 else 0 := by
  induction m generalizing a b with
  | zero =>
    rw [tabooExteriorPow_zero, add_zero]
    by_cases hab : a = b
    · subst hab; simp
    · rw [ite_eq_right hab, ite_eq_right (Ne.symm hab)]
  | succ m ih =>
    rw [tabooExteriorPow_succ]
    simp_rw [ih]
    have hterm : (fun c : ℕ ↦
        rightShiftNat (α + 1 + a) (α + 1 + c) * (if b = c + m then (1 : ℝ) else 0)) =
        fun c : ℕ ↦ if c = a + 1 then (if b = a + (m + 1) then 1 else 0) else 0 := by
      ext c
      unfold rightShiftNat
      by_cases hc : c = a + 1
      · subst hc
        have heq : α + 1 + (a + 1) = α + 1 + a + 1 := by omega
        have heq2 : a + 1 + m = a + (m + 1) := by omega
        simp [heq, heq2]
      · have hne : α + 1 + c ≠ α + 1 + a + 1 := by omega
        simp [hc, hne]
    rw [hterm, tsum_ite_eq]

/-- For `PaperLib.ProbabilityTheory.rightShiftNat`, every $m$-step exterior taboo row sum equals
$1$, so the exterior absorption hypothesis fails for every $\alpha$ and $a$. -/
lemma not_tendsto_tabooExteriorPow_rightShiftNat (α a : ℕ) :
    ¬ Tendsto (fun m ↦ ∑' b, tabooExteriorPow rightShiftNat α m a b) atTop (𝓝 0) := by
  have hconst : (fun m : ℕ ↦ ∑' b, tabooExteriorPow rightShiftNat α m a b) = fun _ ↦ (1 : ℝ) := by
    ext m
    simp_rw [tabooExteriorPow_rightShiftNat]
    rw [tsum_eq_single (a + m) fun b hb ↦ by rw [ite_eq_right hb]]
    simp
  rw [hconst]
  intro hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- Without exterior absorption,
`PaperLib.ProbabilityTheory.censoredMatrix PaperLib.ProbabilityTheory.rightShiftNat α` fails to be
row-stochastic: its last row $\alpha$ is identically zero. -/
lemma not_isStochasticMatrix_censoredMatrix_rightShiftNat (α : ℕ) :
    ¬ IsStochasticMatrix (censoredMatrix rightShiftNat α) := by
  intro hst
  let i₀ : Fin (α + 1) := ⟨α, Nat.lt_succ_self α⟩
  have hrow : ∀ j : Fin (α + 1), censoredMatrix rightShiftNat α i₀ j = 0 := by
    intro j
    rw [censoredMatrix_apply]
    have h1 : rightShiftNat i₀.val j.val = 0 := by
      unfold rightShiftNat
      have hj : j.val ≠ i₀.val + 1 := by
        have := j.isLt
        dsimp [i₀]
        omega
      rw [ite_eq_right hj]
    have h2 : ∀ a : ℕ, exteriorFirstReturn rightShiftNat α a j = 0 := by
      intro a
      rw [exteriorFirstReturn_apply]
      have hterm : ∀ m b : ℕ,
          tabooExteriorPow rightShiftNat α m a b * rightShiftNat (α + 1 + b) j.val = 0 := by
        intro m b
        have hj : j.val ≠ α + 1 + b + 1 := by
          have := j.isLt
          omega
        simp [rightShiftNat, hj]
      simp [hterm]
    simp only [h1, h2, mul_zero, tsum_zero, add_zero]
  have hsum := hst.row_sum i₀
  rw [Finset.sum_congr rfl fun j _ ↦ hrow j, Finset.sum_const_zero] at hsum
  exact zero_ne_one hsum

end Witnesses

end PaperLib.ProbabilityTheory
