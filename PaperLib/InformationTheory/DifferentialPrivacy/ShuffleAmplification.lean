module

public import PaperLib.InformationTheory.DifferentialPrivacy.Defs
public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.InformationTheory.DifferentialPrivacy.LocalDifferentialPrivacy.Defs
public import PaperLib.InformationTheory.DifferentialPrivacy.CrossStackInterop.HockeyStickRenyi
public import PaperLib.Probability.Concentration.MultiplicativeChernoff

import PaperLib.InformationTheory.DifferentialPrivacy.GroupPrivacy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Privacy Amplification by Shuffling (Feldman–McMillan–Talwar)

This module formalizes the Feldman–McMillan–Talwar (FMT21) privacy amplification theorem for the
shuffle model of differential privacy on finite report spaces: if each of $n$ users applies an
$\varepsilon_0$-pure locally differentially private randomizer $R : X \to Y \to \mathbb{R}$ to
their record and the reports are released in a uniformly random order, then the resulting
mechanism is $(\varepsilon, \delta)$-differentially private with
$$\varepsilon = \log\Bigl(1 + 8 \sqrt{\tfrac{\log(2/\delta)}{(n - 1) e^{-\varepsilon_0}}}
  + \tfrac{8}{(n - 1) e^{-\varepsilon_0}}\Bigr)$$
whenever $16 \log(2/\delta) \le (n - 1) e^{-\varepsilon_0}$ (equivalently
$\varepsilon_0 \le \log\bigl((n - 1) / (16 \log(2/\delta))\bigr)$).

The proof follows the clone reduction of FMT21:

1. **Clone decomposition** (`cloneDecomposition_eq`): with $q = e^{-\varepsilon_0}$, every report
   distribution splits as $R(x) = \tfrac{q}{2} R(x_0) + \tfrac{q}{2} R(x_0') + (1 - q) L_x$.
2. **Exact post-processing reduction** (`compKernel_cloneDistP_eq_shuffleKernel`,
   `compKernel_cloneDistQ_eq_shuffleKernel`): for datasets $D, D'$ differing in the first record,
   the shuffled outputs are post-processings, by one explicit discrete Markov kernel, of the clone
   count distributions `cloneDistP` (of $(A + 1, C - A)$ with $C \sim \mathrm{Bin}(n - 1, q)$,
   $A \mid C \sim \mathrm{Bin}(C, 1/2)$) and its coordinate swap `cloneDistQ`. The proof expands
   the product kernel over nested clone sets $T \subseteq S$ and matches the two sides by the
   double counting $(T, j) \mapsto (T \cup \{j\}, j)$ through permutation invariance of the
   shuffle.
3. **Clone-pair hockey-stick bound** (`sum_max_cloneDistP_sub_le`,
   `hockeyStickDivReal_cloneDistP_cloneDistQ_le`): the exact likelihood ratio
   $P(a, b) / Q(a, b) = a / b$ together with a multiplicative Chernoff lower tail for $C$ and a
   fair-coin Hoeffding upper tail for $A$ gives
   $E_{e^\varepsilon}(P \Vert Q) \le \delta$.

The shuffle mechanism is formalized directly as a discrete Markov kernel on $n$-record datasets
(`shuffleKernel`), averaging the product kernel `PaperLib.InformationTheory.piKernel` over all
permutations of the report vector.

## Main definitions

All declarations live in the namespace
`PaperLib.InformationTheory.DifferentialPrivacy.ShuffleAmplification`.

- `ShuffleAmplification.shuffleKernel`: the discrete shuffle mechanism.
- `ShuffleAmplification.cloneLeftover`: the FMT21 leftover distribution (guarding the degenerate
  case $\varepsilon_0 = 0$).
- `ShuffleAmplification.binomPMF`, `ShuffleAmplification.cloneDistP`,
  `ShuffleAmplification.cloneDistQ`: binomial masses and the clone count distributions on
  `Fin (m + 2) × Fin (m + 2)`.
- `ShuffleAmplification.clonePostProcessKernel`: the explicit clone post-processing Markov kernel.
- `ShuffleAmplification.fmt21Eps`: the amplified privacy parameter.

## Main results

- `ShuffleAmplification.isDiscreteMarkovKernel_shuffleKernel`,
  `ShuffleAmplification.shuffleKernel_comp_perm`: the shuffle mechanism is a permutation-invariant
  discrete Markov kernel.
- `ShuffleAmplification.isProbDist_cloneLeftover`, `ShuffleAmplification.cloneDecomposition_eq`: the
  FMT21 clone decomposition.
- `ShuffleAmplification.isProbDist_cloneDistP`, `ShuffleAmplification.isProbDist_cloneDistQ`,
  `ShuffleAmplification.cloneDistP_eq_ratio_mul_cloneDistQ`: clone count distributions and their
  exact likelihood ratio.
- `ShuffleAmplification.isDiscreteMarkovKernel_clonePostProcessKernel`,
  `ShuffleAmplification.compKernel_cloneDistP_eq_shuffleKernel`,
  `ShuffleAmplification.compKernel_cloneDistQ_eq_shuffleKernel`: the exact post-processing
  reduction.
- `ShuffleAmplification.sum_max_cloneDistP_sub_le`,
  `ShuffleAmplification.hockeyStickDivReal_cloneDistP_cloneDistQ_le`: the clone-pair hockey-stick
  bound.
- `ShuffleAmplification.isApproxDP_shuffleKernel_fmt21`,
  `ShuffleAmplification.isDifferentiallyPrivate_shuffleKernel_fmt21`,
  `ShuffleAmplification.fmt21Eps_le`: the FMT21 privacy amplification theorem and the elementary
  bound on $\varepsilon$.
- `ShuffleAmplification.isApproxDP_shuffleKernel_randomizedResponseKernel`: non-vacuity and strict
  amplification witness ($n = 2049$ shuffled Warner randomized responses with
  $\varepsilon_0 = \log 2$ are $(\log(161/128), 2/e)$-differentially private).

## References

- V. Feldman, A. McMillan, and K. Talwar, *Hiding Among the Clones: A Simple and Nearly Optimal
  Analysis of Privacy Amplification by Shuffling*, 2021 IEEE 62nd Annual Symposium on Foundations
  of Computer Science (FOCS 2021), 954–964, `doi:10.1109/FOCS52979.2021.00096`,
  `arXiv:2012.12803` (Theorem 3.1 and its clone reduction).
- Ú. Erlingsson, V. Feldman, I. Mironov, A. Raghunathan, K. Talwar, and A. Thakurta,
  *Amplification by Shuffling: From Local to Central Differential Privacy via Anonymity*,
  Proceedings of the 30th Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2019),
  2468–2479, `doi:10.1137/1.9781611975482.151`.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open _root_.InformationTheory
open scoped BigOperators

namespace PaperLib.InformationTheory.DifferentialPrivacy.ShuffleAmplification

/-! ### The discrete shuffle mechanism -/

section ShuffleKernel

variable {X Y : Type*}

/-- The shuffle mechanism: each of the $n$ records $D_i$ is randomized independently by the local
randomizer $R$, and the resulting reports are released in a uniformly random order,
$\mathcal{S}(D)(z) = \frac{1}{n!} \sum_{\pi \in S_n} \prod_{i} R(D_i, z_{\pi(i)})$. -/
@[expose] noncomputable def shuffleKernel (n : ℕ) (R : X → Y → ℝ) (D : Fin n → X)
    (z : Fin n → Y) : ℝ :=
  (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) * ∑ π : Equiv.Perm (Fin n), piKernel R D (z ∘ π)

/-- Unfolding formula for `shuffleKernel`. -/
lemma shuffleKernel_def (n : ℕ) (R : X → Y → ℝ) (D : Fin n → X) (z : Fin n → Y) :
    shuffleKernel n R D z =
      (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
        ∑ π : Equiv.Perm (Fin n), piKernel R D (z ∘ π) := rfl

/-- The shuffle of the records `D` is a probability distribution as soon as every report
distribution $R(D_i)$ is. -/
theorem isProbDist_shuffleKernel [Fintype Y] {n : ℕ} {R : X → Y → ℝ} {D : Fin n → X}
    (hD : ∀ i, IsProbDist (R (D i))) : IsProbDist (shuffleKernel n R D) := by
  have hpi : IsProbDist (piKernel R D) :=
    isDiscreteMarkovKernel_piKernel (M := fun i : Fin n ↦ R (D i)) (n := n) hD id
  have hcard : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hsum : ∀ π : Equiv.Perm (Fin n), ∑ z : Fin n → Y, piKernel R D (z ∘ π) = 1 := by
    intro π
    rw [← hpi.sum_eq_one]
    exact Fintype.sum_equiv (Equiv.arrowCongr π.symm (Equiv.refl Y)) _ _ (fun z ↦ rfl)
  refine ⟨fun z ↦ ?_, ?_⟩
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun π _ ↦ hpi.nonneg _)
  · simp only [shuffleKernel_def, ← Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun π _ ↦ hsum π]
    simp [hcard]

/-- The shuffle of a discrete Markov kernel is a discrete Markov kernel on $n$-record datasets. -/
theorem isDiscreteMarkovKernel_shuffleKernel [Fintype Y] {n : ℕ} {R : X → Y → ℝ}
    (hR : IsDiscreteMarkovKernel R) : IsDiscreteMarkovKernel (shuffleKernel n R) :=
  fun _ ↦ isProbDist_shuffleKernel fun _ ↦ hR _

/-- The shuffle mechanism is invariant under permutations of the input records. -/
theorem shuffleKernel_comp_perm {n : ℕ} (R : X → Y → ℝ) (D : Fin n → X)
    (σ : Equiv.Perm (Fin n)) (z : Fin n → Y) :
    shuffleKernel n R (D ∘ σ) z = shuffleKernel n R D z := by
  simp only [shuffleKernel_def, piKernel_apply, Function.comp_apply]
  congr 1
  have h : ∀ π : Equiv.Perm (Fin n), ∏ i, R (D (σ i)) (z (π i)) =
      ∏ j, R (D j) (z ((π * σ⁻¹) j)) := by
    intro π
    rw [← Equiv.prod_comp σ (fun j ↦ R (D j) (z ((π * σ⁻¹) j)))]
    simp [Equiv.Perm.mul_apply]
  rw [Finset.sum_congr rfl fun π _ ↦ h π]
  exact Fintype.sum_equiv (Equiv.mulRight σ⁻¹) _ _ (fun π ↦ rfl)

end ShuffleKernel

/-! ### The Feldman–McMillan–Talwar clone decomposition -/

section CloneDecomposition

variable {X Y : Type*}

/-- The leftover distribution of the FMT21 clone decomposition: for $q = e^{-\varepsilon_0} < 1$,
$L_x = (R(x) - \tfrac{q}{2} R(x_0) - \tfrac{q}{2} R(x_0')) / (1 - q)$; for $\varepsilon_0 = 0$ the
leftover weight $1 - q$ vanishes and we set $L_x = R(x_0)$ to avoid division by zero. -/
@[expose] noncomputable def cloneLeftover (R : X → Y → ℝ) (ε₀ : ℝ) (x₀ x₀' x : X) (y : Y) : ℝ :=
  if ε₀ = 0 then R x₀ y else
    (R x y - (Real.exp (-ε₀) / 2) * R x₀ y - (Real.exp (-ε₀) / 2) * R x₀' y) /
      (1 - Real.exp (-ε₀))

/-- Unfolding formula for `cloneLeftover`. -/
lemma cloneLeftover_def (R : X → Y → ℝ) (ε₀ : ℝ) (x₀ x₀' x : X) (y : Y) :
    cloneLeftover R ε₀ x₀ x₀' x y =
      if ε₀ = 0 then R x₀ y else
        (R x y - (Real.exp (-ε₀) / 2) * R x₀ y - (Real.exp (-ε₀) / 2) * R x₀' y) /
          (1 - Real.exp (-ε₀)) := rfl

/-- Pure local differential privacy gives the pointwise lower bound
$e^{-\varepsilon} R(x', y) \le R(x, y)$. -/
private lemma exp_neg_mul_le_of_isPureLocalDP {R : X → Y → ℝ} {ε : ℝ} (hLDP : IsPureLocalDP R ε)
    (x x' : X) (y : Y) : Real.exp (-ε) * R x' y ≤ R x y := by
  have h := hLDP.pointwise x' x y
  have he : Real.exp (-ε) * Real.exp ε = 1 := by rw [← Real.exp_add]; simp
  calc Real.exp (-ε) * R x' y ≤ Real.exp (-ε) * (Real.exp ε * R x y) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = R x y := by rw [← mul_assoc, he, one_mul]

/-- The FMT21 leftover distribution is a probability distribution. -/
theorem isProbDist_cloneLeftover [Fintype Y] {R : X → Y → ℝ} {ε₀ : ℝ}
    (hR : IsDiscreteMarkovKernel R) (hLDP : IsPureLocalDP R ε₀) (hε₀ : 0 ≤ ε₀) (x₀ x₀' x : X) :
    IsProbDist (cloneLeftover R ε₀ x₀ x₀' x) := by
  by_cases h0 : ε₀ = 0
  · simpa [cloneLeftover_def, h0] using hR x₀
  have hpos : 0 < ε₀ := lt_of_le_of_ne hε₀ (Ne.symm h0)
  have hq : Real.exp (-ε₀) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hq' : 0 < 1 - Real.exp (-ε₀) := by linarith
  refine ⟨fun y ↦ ?_, ?_⟩
  · simp only [cloneLeftover_def, h0, ite_false]
    have h1 := exp_neg_mul_le_of_isPureLocalDP hLDP x x₀ y
    have h2 := exp_neg_mul_le_of_isPureLocalDP hLDP x x₀' y
    exact div_nonneg (by linarith) hq'.le
  · simp only [cloneLeftover_def, h0, ite_false, ← Finset.sum_div, Finset.sum_sub_distrib,
      ← Finset.mul_sum, (hR x).sum_eq_one, (hR x₀).sum_eq_one, (hR x₀').sum_eq_one]
    field_simp
    ring

/-- **FMT21 clone decomposition** (Feldman–McMillan–Talwar): for an
$\varepsilon_0$-pure locally differentially private randomizer $R$ and $q = e^{-\varepsilon_0}$,
every report distribution splits as
$R(x) = \tfrac{q}{2} R(x_0) + \tfrac{q}{2} R(x_0') + (1 - q) L_x$. -/
theorem cloneDecomposition_eq {R : X → Y → ℝ} {ε₀ : ℝ} (hLDP : IsPureLocalDP R ε₀)
    (x₀ x₀' x : X) (y : Y) :
    R x y = (Real.exp (-ε₀) / 2) * R x₀ y + (Real.exp (-ε₀) / 2) * R x₀' y +
      (1 - Real.exp (-ε₀)) * cloneLeftover R ε₀ x₀ x₀' x y := by
  by_cases h0 : ε₀ = 0
  · subst h0
    have h1 := hLDP.pointwise x x₀ y
    have h2 := hLDP.pointwise x₀ x y
    have h3 := hLDP.pointwise x x₀' y
    have h4 := hLDP.pointwise x₀' x y
    simp only [Real.exp_zero, one_mul, neg_zero] at h1 h2 h3 h4 ⊢
    simp only [sub_self, zero_mul, add_zero]
    linarith
  · have hq : 1 - Real.exp (-ε₀) ≠ 0 := by
      intro h
      have : Real.exp (-ε₀) = Real.exp 0 := by rw [Real.exp_zero]; linarith
      exact h0 (by simpa using Real.exp_injective this)
    rw [cloneLeftover_def, ite_eq_right h0]
    field_simp
    ring

end CloneDecomposition

/-! ### Clone count distributions -/

section CloneDistributions

/-- The binomial probability mass function
$\mathrm{Bin}(k, p)(j) = \binom{k}{j} p^j (1 - p)^{k - j}$. -/
@[expose] noncomputable def binomPMF (k : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  (k.choose j : ℝ) * p ^ j * (1 - p) ^ (k - j)

/-- Unfolding formula for `binomPMF`. -/
lemma binomPMF_def (k : ℕ) (p : ℝ) (j : ℕ) :
    binomPMF k p j = (k.choose j : ℝ) * p ^ j * (1 - p) ^ (k - j) := rfl

/-- Binomial probabilities with parameter $p \in [0, 1]$ are nonnegative. -/
lemma binomPMF_nonneg {k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : ℕ) :
    0 ≤ binomPMF k p j := by
  unfold binomPMF
  have : 0 ≤ 1 - p := by linarith
  positivity

/-- Binomial probabilities sum to one. -/
lemma sum_binomPMF (k : ℕ) (p : ℝ) : ∑ j ∈ range (k + 1), binomPMF k p j = 1 := by
  have h := (add_pow p (1 - p) k).symm
  simp only [add_sub_cancel, one_pow] at h
  rw [← h]
  exact Finset.sum_congr rfl fun j _ ↦ by unfold binomPMF; ring

/-- The fair-coin binomial mass $\mathrm{Bin}(c, 1/2)(k) = \binom{c}{k} 2^{-c}$ for $k \le c$. -/
private lemma binomPMF_half {c k : ℕ} (hk : k ≤ c) :
    binomPMF c (1 / 2) k = (c.choose k : ℝ) * (1 / 2) ^ c := by
  unfold binomPMF
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_assoc, ← pow_add, Nat.add_sub_cancel' hk]

/-- Distribution of the FMT21 clone counts $(A + 1, C - A)$ on the dataset $D$, where
$C \sim \mathrm{Bin}(m, q)$ and $A \mid C \sim \mathrm{Bin}(C, 1/2)$, carried on
`Fin (m + 2) × Fin (m + 2)`. -/
@[expose] noncomputable def cloneDistP (m : ℕ) (q : ℝ) (ab : Fin (m + 2) × Fin (m + 2)) : ℝ :=
  if 1 ≤ ab.1.val ∧ ab.1.val + ab.2.val ≤ m + 1 then
    binomPMF m q (ab.1.val + ab.2.val - 1) *
      binomPMF (ab.1.val + ab.2.val - 1) (1 / 2) (ab.1.val - 1)
  else 0

/-- Unfolding formula for `cloneDistP`. -/
lemma cloneDistP_def (m : ℕ) (q : ℝ) (ab : Fin (m + 2) × Fin (m + 2)) :
    cloneDistP m q ab =
      if 1 ≤ ab.1.val ∧ ab.1.val + ab.2.val ≤ m + 1 then
        binomPMF m q (ab.1.val + ab.2.val - 1) *
          binomPMF (ab.1.val + ab.2.val - 1) (1 / 2) (ab.1.val - 1)
      else 0 := rfl

/-- Distribution of the FMT21 clone counts on the neighbouring dataset $D'$: the coordinate swap
of `cloneDistP`. -/
@[expose] noncomputable def cloneDistQ (m : ℕ) (q : ℝ) (ab : Fin (m + 2) × Fin (m + 2)) : ℝ :=
  cloneDistP m q (ab.2, ab.1)

/-- Unfolding formula for `cloneDistQ`. -/
lemma cloneDistQ_def (m : ℕ) (q : ℝ) (ab : Fin (m + 2) × Fin (m + 2)) :
    cloneDistQ m q ab = cloneDistP m q (ab.2, ab.1) := rfl

/-- Reindexing the clone-count carrier: sums over admissible pairs $(a, b)$ with $1 \le a$ and
$a + b \le m + 1$ are sums over $(c, k) = (a + b - 1, a - 1)$ with $k \le c \le m$. -/
private lemma sum_pair_eq_sum_range (m : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ ab : Fin (m + 2) × Fin (m + 2),
        (if 1 ≤ ab.1.val ∧ ab.1.val + ab.2.val ≤ m + 1 then
          F (ab.1.val + ab.2.val - 1) (ab.1.val - 1) else 0) =
      ∑ c ∈ range (m + 1), ∑ k ∈ range (c + 1), F c k := by
  rw [Finset.sum_sigma', ← Finset.sum_filter]
  refine Finset.sum_bij' (fun ab _ ↦ ⟨ab.1.val + ab.2.val - 1, ab.1.val - 1⟩)
    (fun ck h ↦ (⟨ck.2 + 1, by simp only [Finset.mem_sigma, Finset.mem_range] at h; omega⟩,
      ⟨ck.1 - ck.2, by simp only [Finset.mem_sigma, Finset.mem_range] at h; omega⟩))
    ?_ ?_ ?_ ?_ ?_
  · intro ab h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    simp only [Finset.mem_sigma, Finset.mem_range]
    omega
  · intro ck h
    simp only [Finset.mem_sigma, Finset.mem_range] at h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro ab h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    ext <;> simp <;> omega
  · intro ck h
    simp only [Finset.mem_sigma, Finset.mem_range] at h
    ext <;> simp; omega
  · intro ab h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    rfl

/-- `cloneDistP m q` is a probability distribution for $q \in [0, 1]$. -/
theorem isProbDist_cloneDistP (m : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsProbDist (cloneDistP m q) := by
  refine ⟨fun ab ↦ ?_, ?_⟩
  · rw [cloneDistP_def]
    split_ifs
    · exact mul_nonneg (binomPMF_nonneg hq0 hq1 _) (binomPMF_nonneg (by norm_num) (by norm_num) _)
    · exact le_rfl
  · simp only [cloneDistP_def]
    rw [sum_pair_eq_sum_range m (fun c k ↦ binomPMF m q c * binomPMF c (1 / 2) k)]
    simp only [← Finset.mul_sum, sum_binomPMF, mul_one]

/-- `cloneDistQ m q` is a probability distribution for $q \in [0, 1]$. -/
theorem isProbDist_cloneDistQ (m : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsProbDist (cloneDistQ m q) := by
  have hP := isProbDist_cloneDistP m hq0 hq1
  refine ⟨fun ab ↦ hP.nonneg _, ?_⟩
  rw [← hP.sum_eq_one]
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun ab ↦ rfl)

/-- **Exact clone likelihood ratio**: for $1 \le a$, $1 \le b$, $a + b \le m + 1$,
$b \cdot P(a, b) = a \cdot Q(a, b)$, i.e. $P(a, b) / Q(a, b) = a / b$. -/
theorem cloneDistP_eq_ratio_mul_cloneDistQ (m : ℕ) (q : ℝ) {a b : Fin (m + 2)}
    (ha : 1 ≤ a.val) (hb : 1 ≤ b.val) (hab : a.val + b.val ≤ m + 1) :
    (b.val : ℝ) * cloneDistP m q (a, b) = (a.val : ℝ) * cloneDistQ m q (a, b) := by
  simp only [cloneDistQ_def, cloneDistP_def]
  rw [ite_eq_left ⟨ha, hab⟩, ite_eq_left ⟨hb, by omega⟩]
  obtain ⟨k, hk⟩ : ∃ k, a.val = k + 1 := ⟨a.val - 1, by omega⟩
  obtain ⟨l, hl⟩ : ∃ l, b.val = l + 1 := ⟨b.val - 1, by omega⟩
  have hc : b.val + a.val - 1 = a.val + b.val - 1 := by omega
  simp only [hc]
  have hc' : a.val + b.val - 1 = k + l + 1 := by omega
  rw [hc', hk, hl, binomPMF_half (by omega), binomPMF_half (by omega)]
  simp only [Nat.add_sub_cancel]
  have key : ((k + l + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
      ((k + l + 1).choose k : ℝ) * ((l : ℝ) + 1) := by
    have := Nat.choose_succ_right_eq (k + l + 1) k
    rw [show k + l + 1 - k = l + 1 by omega] at this
    exact_mod_cast this
  have key2 : ((k + l + 1).choose l : ℝ) = ((k + l + 1).choose (k + 1) : ℝ) := by
    rw [← Nat.choose_symm (show l ≤ k + l + 1 by omega)]
    congr 2
    omega
  rw [key2]
  push_cast
  linear_combination (-binomPMF m q (k + l + 1) * (1 / 2) ^ (k + l + 1)) * key

end CloneDistributions

/-! ### Exact clone post-processing reduction -/

section ClonePostProcessing

variable {Y : Type*}

/-- Expansion of a product of trinomials into a sum over nested subsets $T \subseteq S \subseteq s$:
$\prod_{i \in s} (\alpha_i + \beta_i + \gamma_i) = \sum_{S \subseteq s} \sum_{T \subseteq S}
\prod_{i \in s} (\alpha_i [i \in T] + \beta_i [i \in S \setminus T] + \gamma_i [i \notin S])$. -/
private lemma prod_add_add_eq_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (α β γ : ι → ℝ) :
    ∏ i ∈ s, (α i + β i + γ i) = ∑ S ∈ s.powerset, ∑ T ∈ S.powerset,
      ∏ i ∈ s, (if i ∈ T then α i else if i ∈ S then β i else γ i) := by
  rw [Finset.prod_add (fun i ↦ α i + β i) γ s]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Finset.prod_add α β S, Finset.sum_mul]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [Finset.mem_powerset] at hS hT
  set f : ι → ℝ := fun i ↦ if i ∈ T then α i else if i ∈ S then β i else γ i with hf
  have h1 : ∏ i ∈ s, f i = (∏ i ∈ s \ S, f i) * ∏ i ∈ S, f i := (Finset.prod_sdiff hS).symm
  have h2 : ∏ i ∈ S, f i = (∏ i ∈ S \ T, f i) * ∏ i ∈ T, f i := (Finset.prod_sdiff hT).symm
  have e1 : ∏ i ∈ s \ S, f i = ∏ i ∈ s \ S, γ i := Finset.prod_congr rfl fun i hi ↦ by
    have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
    have hiT : i ∉ T := fun h ↦ hiS (hT h)
    simp [hf, hiS, hiT]
  have e2 : ∏ i ∈ S \ T, f i = ∏ i ∈ S \ T, β i := Finset.prod_congr rfl fun i hi ↦ by
    obtain ⟨hiS, hiT⟩ := Finset.mem_sdiff.mp hi
    simp [hf, hiS, hiT]
  have e3 : ∏ i ∈ T, f i = ∏ i ∈ T, α i := Finset.prod_congr rfl fun i hi ↦ by simp [hf, hi]
  rw [h1, h2, e1, e2, e3]
  ring

/-- Product of a two-valued indicator weight:
$\prod_{i} (a [i \in S] + b [i \notin S]) = a^{|S|} b^{m - |S|}$. -/
private lemma prod_ite_mem_eq_pow {m : ℕ} (S : Finset (Fin m)) (a b : ℝ) :
    ∏ i : Fin m, (if i ∈ S then a else b) = a ^ S.card * b ^ (m - S.card) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.filter_not, Finset.card_sdiff, Finset.card_univ, Fintype.card_fin,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.inter_univ]

/-- Grouping the subsets of a finite set by cardinality. -/
private lemma sum_powerset_eq_sum_powersetCard {α : Type*} (s : Finset α)
    (f : Finset α → ℝ) :
    ∑ S ∈ s.powerset, f S = ∑ c ∈ range (s.card + 1), ∑ S ∈ powersetCard c s, f S := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := range (s.card + 1))
    (fun S hS ↦ mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp hS))))]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [powersetCard_eq_filter]

/-- Regrouping nested subsets $T \subseteq S$ of `Fin m` by their cardinalities
$(|S|, |T|) = (c, k)$. -/
private lemma sum_powerset_powerset_eq {m : ℕ} (G : Finset (Fin m) → Finset (Fin m) → ℝ) :
    ∑ S ∈ (univ : Finset (Fin m)).powerset, ∑ T ∈ S.powerset, G S T =
      ∑ c ∈ range (m + 1), ∑ k ∈ range (c + 1),
        ∑ S ∈ powersetCard c (univ : Finset (Fin m)), ∑ T ∈ powersetCard k S, G S T := by
  rw [sum_powerset_eq_sum_powersetCard, Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  calc ∑ S ∈ powersetCard c (univ : Finset (Fin m)), ∑ T ∈ S.powerset, G S T
      = ∑ S ∈ powersetCard c (univ : Finset (Fin m)), ∑ k ∈ range (c + 1),
          ∑ T ∈ powersetCard k S, G S T := Finset.sum_congr rfl fun S hS ↦ by
        rw [sum_powerset_eq_sum_powersetCard, (mem_powersetCard.mp hS).2]
    _ = _ := Finset.sum_comm

/-- Number of nested pairs $T \subseteq S \subseteq [m]$ with $|S| = c$ and $|T| = k$. -/
private lemma sum_powersetCard_powersetCard_one (m c k : ℕ) :
    ∑ S ∈ powersetCard c (univ : Finset (Fin m)), ∑ _T ∈ powersetCard k S, (1 : ℝ) =
      (m.choose c : ℝ) * (c.choose k : ℝ) := by
  rw [Finset.sum_congr rfl fun S hS ↦ by
    rw [Finset.sum_const, Finset.card_powersetCard, (mem_powersetCard.mp hS).2]]
  simp

/-- A uniform average over nested pairs $T \subseteq S \subseteq [m]$ with $|S| = c \le m$ and
$|T| = k \le c$ of probability distributions is a probability distribution. -/
private lemma isProbDist_avg {Z : Type*} [Fintype Z] {m c k : ℕ} (hc : c ≤ m) (hk : k ≤ c)
    (g : Finset (Fin m) → Finset (Fin m) → Z → ℝ) (hg : ∀ S T, IsProbDist (g S T)) :
    IsProbDist (fun z ↦ (1 / ((m.choose c : ℝ) * (c.choose k : ℝ))) *
      ∑ S ∈ powersetCard c (univ : Finset (Fin m)), ∑ T ∈ powersetCard k S, g S T z) := by
  have hC : (m.choose c : ℝ) * (c.choose k : ℝ) ≠ 0 := by
    have h1 := Nat.choose_pos hc
    have h2 := Nat.choose_pos hk
    positivity
  refine ⟨fun z ↦ ?_, ?_⟩
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun S _ ↦ ?_)
    exact Finset.sum_nonneg fun T _ ↦ (hg S T).nonneg z
  · rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := univ (α := Z)), (hg _ _).sum_eq_one]
    rw [sum_powersetCard_powersetCard_one]
    field_simp
    exact div_self hC

/-- Clone configuration: the first record reports from `e`, records in `T` from `R₀`, records in
`S \ T` from `R₁`, and the remaining records from their leftover distributions `L i`. -/
private def cfgFam {m : ℕ} (e R₀ R₁ : Y → ℝ) (L : Fin m → Y → ℝ) (S T : Finset (Fin m)) :
    Fin (m + 1) → Y → ℝ :=
  Fin.cons e (fun i y ↦ if i ∈ T then R₀ y else if i ∈ S then R₁ y else L i y)

/-- Shuffled output distribution of a clone configuration. -/
private noncomputable def cfgShuffle {m : ℕ} (e R₀ R₁ : Y → ℝ) (L : Fin m → Y → ℝ)
    (S T : Finset (Fin m)) (z : Fin (m + 1) → Y) : ℝ :=
  shuffleKernel (m + 1) (fun (μ : Y → ℝ) (y : Y) ↦ μ y) (cfgFam e R₀ R₁ L S T) z

/-- Shuffled clone configurations are probability distributions. -/
private lemma isProbDist_cfgShuffle [Fintype Y] {m : ℕ} {e R₀ R₁ : Y → ℝ} {L : Fin m → Y → ℝ}
    (he : IsProbDist e) (hR₀ : IsProbDist R₀) (hR₁ : IsProbDist R₁) (hL : ∀ i, IsProbDist (L i))
    (S T : Finset (Fin m)) : IsProbDist (cfgShuffle e R₀ R₁ L S T) := by
  refine isProbDist_shuffleKernel fun j ↦ ?_
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simpa [cfgFam] using he
  · by_cases h1 : i ∈ T
    · simpa [cfgFam, h1] using hR₀
    · by_cases h2 : i ∈ S
      · simpa [cfgFam, h1, h2] using hR₁
      · simpa [cfgFam, h1, h2] using hL i

/-- Swapping the first record with a clone $j \in S \setminus T$ turns the configuration with first
report `R₀` and `R₀`-clones `T` into the configuration with first report `R₁` and `R₀`-clones
`insert j T`. -/
private lemma cfgShuffle_eq_insert {m : ℕ} (R₀ R₁ : Y → ℝ) (L : Fin m → Y → ℝ)
    {S T : Finset (Fin m)} {j : Fin m} (hjS : j ∈ S) (hjT : j ∉ T) (z : Fin (m + 1) → Y) :
    cfgShuffle R₀ R₀ R₁ L S T z = cfgShuffle R₁ R₀ R₁ L S (insert j T) z := by
  unfold cfgShuffle
  rw [← shuffleKernel_comp_perm _ (cfgFam R₀ R₀ R₁ L S T) (Equiv.swap 0 j.succ)]
  congr 1
  funext x
  refine Fin.cases ?_ (fun i ↦ ?_) x
  · simp [cfgFam, hjS, hjT]
  · by_cases hij : i = j
    · subst hij
      simp [cfgFam]
    · have hs : Equiv.swap (0 : Fin (m + 1)) j.succ i.succ = i.succ :=
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i) (fun h ↦ hij (Fin.succ_injective _ h))
      simp [cfgFam, hs, hij]

/-- **Clone double counting**: for $|S| = c$,
$(c - k) \sum_{|T| = k} \mathcal{S}_{R_0}(S, T) =
(k + 1) \sum_{|T| = k + 1} \mathcal{S}_{R_1}(S, T)$,
via the bijection $(T, j) \mapsto (T \cup \{j\}, j)$ for $j \in S \setminus T$. -/
private lemma cfgShuffle_double_count {m : ℕ} (R₀ R₁ : Y → ℝ) (L : Fin m → Y → ℝ)
    (S : Finset (Fin m)) (k : ℕ) (z : Fin (m + 1) → Y) :
    ((S.card - k : ℕ) : ℝ) * ∑ T ∈ powersetCard k S, cfgShuffle R₀ R₀ R₁ L S T z =
      ((k + 1 : ℕ) : ℝ) * ∑ T ∈ powersetCard (k + 1) S, cfgShuffle R₁ R₀ R₁ L S T z := by
  have hL : ((S.card - k : ℕ) : ℝ) * ∑ T ∈ powersetCard k S, cfgShuffle R₀ R₀ R₁ L S T z =
      ∑ T ∈ powersetCard k S, ∑ _j ∈ S \ T, cfgShuffle R₀ R₀ R₁ L S T z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    obtain ⟨hTS, hTk⟩ := mem_powersetCard.mp hT
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hTS, hTk]
  have hR : ((k + 1 : ℕ) : ℝ) * ∑ T ∈ powersetCard (k + 1) S, cfgShuffle R₁ R₀ R₁ L S T z =
      ∑ T ∈ powersetCard (k + 1) S, ∑ _j ∈ T, cfgShuffle R₁ R₀ R₁ L S T z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, (mem_powersetCard.mp hT).2]
  rw [hL, hR, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ ↦ ⟨insert p.2 p.1, p.2⟩) (fun p _ ↦ ⟨p.1.erase p.2, p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨T, j⟩ h
    simp only [Finset.mem_sigma, mem_powersetCard, Finset.mem_sdiff] at h ⊢
    obtain ⟨⟨hTS, hTk⟩, hjS, hjT⟩ := h
    exact ⟨⟨Finset.insert_subset hjS hTS, by rw [Finset.card_insert_of_notMem hjT, hTk]⟩,
      Finset.mem_insert_self j T⟩
  · rintro ⟨T, j⟩ h
    simp only [Finset.mem_sigma, mem_powersetCard, Finset.mem_sdiff] at h ⊢
    obtain ⟨⟨hTS, hTk⟩, hjT⟩ := h
    refine ⟨⟨(Finset.erase_subset j T).trans hTS, ?_⟩, hTS hjT, Finset.notMem_erase j T⟩
    rw [Finset.card_erase_of_mem hjT, hTk, Nat.add_sub_cancel]
  · rintro ⟨T, j⟩ h
    simp only [Finset.mem_sigma, mem_powersetCard, Finset.mem_sdiff] at h
    simp [Finset.erase_insert h.2.2]
  · rintro ⟨T, j⟩ h
    simp only [Finset.mem_sigma, mem_powersetCard] at h
    simp [Finset.insert_erase h.2]
  · rintro ⟨T, j⟩ h
    simp only [Finset.mem_sigma, mem_powersetCard, Finset.mem_sdiff] at h
    exact cfgShuffle_eq_insert R₀ R₁ L h.2.1 h.2.2 z

/-- Pointwise expansion of a product kernel whose last $m$ coordinates follow the clone
decomposition $f_i = \tfrac{q}{2} R_0 + \tfrac{q}{2} R_1 + (1 - q) L_i$. -/
private lemma prod_cons_eq_sum {m : ℕ} (e R₀ R₁ : Y → ℝ) (L : Fin m → Y → ℝ) (q : ℝ)
    (f : Fin m → Y → ℝ) (hf : ∀ i y, f i y = q / 2 * R₀ y + q / 2 * R₁ y + (1 - q) * L i y)
    (w : Fin (m + 1) → Y) :
    ∏ j, (Fin.cons e f : Fin (m + 1) → Y → ℝ) j (w j) =
      ∑ S ∈ (univ : Finset (Fin m)).powerset, ∑ T ∈ S.powerset,
        (q / 2) ^ S.card * (1 - q) ^ (m - S.card) * ∏ j, cfgFam e R₀ R₁ L S T j (w j) := by
  simp only [Fin.prod_univ_succ, cfgFam, Fin.cons_zero, Fin.cons_succ, hf]
  rw [prod_add_add_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [Finset.mem_powerset] at hT
  have h : ∏ i : Fin m, (if i ∈ T then q / 2 * R₀ (w i.succ) else
      if i ∈ S then q / 2 * R₁ (w i.succ) else (1 - q) * L i (w i.succ)) =
      (∏ i : Fin m, if i ∈ S then q / 2 else 1 - q) *
        ∏ i : Fin m, (if i ∈ T then R₀ (w i.succ) else
          if i ∈ S then R₁ (w i.succ) else L i (w i.succ)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases h1 : i ∈ T
    · simp [h1, hT h1]
    · by_cases h2 : i ∈ S <;> simp [h1, h2]
  rw [h, prod_ite_mem_eq_pow]
  ring

/-- Expansion of the shuffled clone mixture into shuffled clone configurations. -/
private lemma shuffle_cons_eq_sum {m : ℕ} (e R₀ R₁ : Y → ℝ) (L : Fin m → Y → ℝ) (q : ℝ)
    (f : Fin m → Y → ℝ) (hf : ∀ i y, f i y = q / 2 * R₀ y + q / 2 * R₁ y + (1 - q) * L i y)
    (z : Fin (m + 1) → Y) :
    shuffleKernel (m + 1) (fun (μ : Y → ℝ) (y : Y) ↦ μ y) (Fin.cons e f) z =
      ∑ S ∈ (univ : Finset (Fin m)).powerset, ∑ T ∈ S.powerset,
        (q / 2) ^ S.card * (1 - q) ^ (m - S.card) * cfgShuffle e R₀ R₁ L S T z := by
  simp only [cfgShuffle, shuffleKernel_def, piKernel_apply, Function.comp_apply]
  simp_rw [prod_cons_eq_sum e R₀ R₁ L q f hf, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun π _ ↦ ?_
  ring

/-- The shuffle of $D$ as the shuffle of the explicit family $(R(D_0), R(D_1), \dots)$. -/
private lemma shuffleKernel_eq_cons {X : Type*} {m : ℕ} (R : X → Y → ℝ)
    (D : Fin (m + 1) → X) :
    shuffleKernel (m + 1) R D = shuffleKernel (m + 1) (fun (μ : Y → ℝ) (y : Y) ↦ μ y)
      (Fin.cons (R (D 0)) (fun i ↦ R (D i.succ))) := by
  have hF : (Fin.cons (R (D 0)) (fun i ↦ R (D i.succ)) : Fin (m + 1) → Y → ℝ) =
      fun j ↦ R (D j) := Fin.cons_self_tail (fun j ↦ R (D j))
  rw [hF]
  rfl

/-- Generic clone post-processing kernel built from report distributions `R₀`, `R₁` and leftover
distributions `L`. -/
private noncomputable def cloneMix {m : ℕ} (R₀ R₁ : Y → ℝ) (L : Fin m → Y → ℝ)
    (ab : Fin (m + 2) × Fin (m + 2)) (z : Fin (m + 1) → Y) : ℝ :=
  if 1 ≤ ab.1.val ∧ ab.1.val + ab.2.val ≤ m + 1 then
    (1 / ((m.choose (ab.1.val + ab.2.val - 1) : ℝ) *
      ((ab.1.val + ab.2.val - 1).choose (ab.1.val - 1) : ℝ))) *
      ∑ S ∈ powersetCard (ab.1.val + ab.2.val - 1) (univ : Finset (Fin m)),
        ∑ T ∈ powersetCard (ab.1.val - 1) S, cfgShuffle R₀ R₀ R₁ L S T z
  else if 1 ≤ ab.2.val ∧ ab.1.val + ab.2.val ≤ m + 1 then
    (1 / ((m.choose (ab.1.val + ab.2.val - 1) : ℝ) *
      ((ab.1.val + ab.2.val - 1).choose ab.1.val : ℝ))) *
      ∑ S ∈ powersetCard (ab.1.val + ab.2.val - 1) (univ : Finset (Fin m)),
        ∑ T ∈ powersetCard ab.1.val S, cfgShuffle R₁ R₀ R₁ L S T z
  else cfgShuffle R₀ R₀ R₁ L ∅ ∅ z

/-- The generic clone post-processing kernel is a discrete Markov kernel. -/
private lemma isDiscreteMarkovKernel_cloneMix [Fintype Y] {m : ℕ} {R₀ R₁ : Y → ℝ}
    {L : Fin m → Y → ℝ} (hR₀ : IsProbDist R₀) (hR₁ : IsProbDist R₁)
    (hL : ∀ i, IsProbDist (L i)) : IsDiscreteMarkovKernel (cloneMix R₀ R₁ L) := by
  intro ab
  by_cases h1 : 1 ≤ ab.1.val ∧ ab.1.val + ab.2.val ≤ m + 1
  · unfold cloneMix
    simp only [h1, and_self, ↓reduceIte]
    exact isProbDist_avg (by omega) (by omega) _
      (fun S T ↦ isProbDist_cfgShuffle hR₀ hR₀ hR₁ hL S T)
  · by_cases h2 : 1 ≤ ab.2.val ∧ ab.1.val + ab.2.val ≤ m + 1
    · unfold cloneMix
      simp only [ite_eq_right h1, ite_eq_left h2]
      exact isProbDist_avg (by omega) (by omega) _
        (fun S T ↦ isProbDist_cfgShuffle hR₁ hR₀ hR₁ hL S T)
    · unfold cloneMix
      simp only [ite_eq_right h1, ite_eq_right h2]
      exact isProbDist_cfgShuffle hR₀ hR₀ hR₁ hL ∅ ∅

/-- Mixing the generic clone kernel by `cloneDistP` recovers the shuffle with first report `R₀`. -/
private lemma sum_cloneDistP_mul_cloneMix {m : ℕ} (R₀ R₁ : Y → ℝ) (L : Fin m → Y → ℝ) (q : ℝ)
    (f : Fin m → Y → ℝ) (hf : ∀ i y, f i y = q / 2 * R₀ y + q / 2 * R₁ y + (1 - q) * L i y)
    (z : Fin (m + 1) → Y) :
    ∑ ab, cloneDistP m q ab * cloneMix R₀ R₁ L ab z =
      shuffleKernel (m + 1) (fun (μ : Y → ℝ) (y : Y) ↦ μ y) (Fin.cons R₀ f) z := by
  rw [shuffle_cons_eq_sum R₀ R₀ R₁ L q f hf, sum_powerset_powerset_eq]
  have hterm : ∀ ab : Fin (m + 2) × Fin (m + 2), cloneDistP m q ab * cloneMix R₀ R₁ L ab z =
      if 1 ≤ ab.1.val ∧ ab.1.val + ab.2.val ≤ m + 1 then
        (fun c k ↦ (q / 2) ^ c * (1 - q) ^ (m - c) *
          ∑ S ∈ powersetCard c (univ : Finset (Fin m)), ∑ T ∈ powersetCard k S,
            cfgShuffle R₀ R₀ R₁ L S T z) (ab.1.val + ab.2.val - 1) (ab.1.val - 1)
      else 0 := by
    intro ab
    by_cases h : 1 ≤ ab.1.val ∧ ab.1.val + ab.2.val ≤ m + 1
    · simp only [cloneDistP_def, cloneMix, h, and_self, ↓reduceIte]
      rw [binomPMF_half (by omega), binomPMF_def]
      have h1 : (m.choose (ab.1.val + ab.2.val - 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have h2 : ((ab.1.val + ab.2.val - 1).choose (ab.1.val - 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      field_simp
      ring
    · simp [cloneDistP_def, h]
  rw [Finset.sum_congr rfl fun ab _ ↦ hterm ab]
  refine (sum_pair_eq_sum_range m (fun c k ↦ (q / 2) ^ c * (1 - q) ^ (m - c) *
    ∑ S ∈ powersetCard c (univ : Finset (Fin m)), ∑ T ∈ powersetCard k S,
      cfgShuffle R₀ R₀ R₁ L S T z)).trans ?_
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Finset.mul_sum, (mem_powersetCard.mp hS).2]

/-- Pointwise form of the `cloneDistQ`-mixture of the generic clone kernel. -/
private lemma cloneDistQ_mul_cloneMix {m : ℕ} (R₀ R₁ : Y → ℝ) (L : Fin m → Y → ℝ) (q : ℝ)
    (z : Fin (m + 1) → Y) (a b : Fin (m + 2)) :
    cloneDistQ m q (a, b) * cloneMix R₀ R₁ L (a, b) z =
      if 1 ≤ b.val ∧ a.val + b.val ≤ m + 1 then
        (q / 2) ^ (a.val + b.val - 1) * (1 - q) ^ (m - (a.val + b.val - 1)) *
          ∑ S ∈ powersetCard (a.val + b.val - 1) (univ : Finset (Fin m)),
            ∑ T ∈ powersetCard a.val S, cfgShuffle R₁ R₀ R₁ L S T z
      else 0 := by
  by_cases hv : 1 ≤ b.val ∧ a.val + b.val ≤ m + 1
  · have hv' : 1 ≤ b.val ∧ b.val + a.val ≤ m + 1 := ⟨hv.1, by omega⟩
    have hc : b.val + a.val - 1 = a.val + b.val - 1 := by omega
    simp only [cloneDistQ_def, cloneDistP_def, cloneMix, ite_eq_left hv', ite_eq_left hv, hc]
    set c := a.val + b.val - 1 with hcdef
    have hCm : (m.choose c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    by_cases ha : 1 ≤ a.val
    · rw [ite_eq_left ⟨ha, hv.2⟩]
      set X := ∑ S ∈ powersetCard c (univ : Finset (Fin m)),
        ∑ T ∈ powersetCard (a.val - 1) S, cfgShuffle R₀ R₀ R₁ L S T z with hX
      set Yv := ∑ S ∈ powersetCard c (univ : Finset (Fin m)),
        ∑ T ∈ powersetCard a.val S, cfgShuffle R₁ R₀ R₁ L S T z with hY
      have hDC : (b.val : ℝ) * X = (a.val : ℝ) * Yv := by
        rw [hX, hY, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have h := cfgShuffle_double_count R₀ R₁ L S (a.val - 1) z
        rw [(mem_powersetCard.mp hS).2, show c - (a.val - 1) = b.val by omega,
          show a.val - 1 + 1 = a.val by omega] at h
        exact h
      have hkey : (a.val : ℝ) * (c.choose a.val : ℝ) =
          (b.val : ℝ) * (c.choose (a.val - 1) : ℝ) := by
        have h := Nat.choose_succ_right_eq c (a.val - 1)
        rw [show a.val - 1 + 1 = a.val by omega, show c - (a.val - 1) = b.val by omega] at h
        rw [mul_comm, mul_comm (b.val : ℝ)]
        exact_mod_cast h
      have hsymm : c.choose (b.val - 1) = c.choose a.val :=
        Nat.choose_symm_of_eq_add (by omega)
      have hCa : (c.choose (a.val - 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have ha0 : (a.val : ℝ) ≠ 0 := by
        have : (0 : ℝ) < a.val := by exact_mod_cast ha
        exact this.ne'
      have hXY : (c.choose a.val : ℝ) * X = (c.choose (a.val - 1) : ℝ) * Yv := by
        refine mul_left_cancel₀ ha0 ?_
        linear_combination X * hkey + (c.choose (a.val - 1) : ℝ) * hDC
      rw [binomPMF_half (by omega), binomPMF_def, hsymm]
      field_simp
      linear_combination (q ^ c * (1 - q) ^ (m - c) * (1 / 2) ^ c) * hXY
    · have ha0 : a.val = 0 := by omega
      rw [ite_eq_right (fun h ↦ ha h.1)]
      have hc0 : c = b.val - 1 := by omega
      rw [binomPMF_half (by omega), binomPMF_def, ha0, ← hc0, Nat.choose_self,
        Nat.choose_zero_right]
      field_simp
      ring
  · have hv' : ¬(1 ≤ b.val ∧ b.val + a.val ≤ m + 1) := fun h ↦ hv ⟨h.1, by omega⟩
    simp [cloneDistQ_def, cloneDistP_def, hv', hv]

/-- Mixing the generic clone kernel by `cloneDistQ` recovers the shuffle with first report `R₁`. -/
private lemma sum_cloneDistQ_mul_cloneMix {m : ℕ} (R₀ R₁ : Y → ℝ) (L : Fin m → Y → ℝ) (q : ℝ)
    (f : Fin m → Y → ℝ) (hf : ∀ i y, f i y = q / 2 * R₀ y + q / 2 * R₁ y + (1 - q) * L i y)
    (z : Fin (m + 1) → Y) :
    ∑ ab, cloneDistQ m q ab * cloneMix R₀ R₁ L ab z =
      shuffleKernel (m + 1) (fun (μ : Y → ℝ) (y : Y) ↦ μ y) (Fin.cons R₁ f) z := by
  rw [shuffle_cons_eq_sum R₁ R₀ R₁ L q f hf, sum_powerset_powerset_eq]
  set F : ℕ → ℕ → ℝ := fun c k ↦ (q / 2) ^ c * (1 - q) ^ (m - c) *
    ∑ S ∈ powersetCard c (univ : Finset (Fin m)), ∑ T ∈ powersetCard (c - k) S,
      cfgShuffle R₁ R₀ R₁ L S T z with hF
  have hswap : ∑ ab, cloneDistQ m q ab * cloneMix R₀ R₁ L ab z =
      ∑ ab : Fin (m + 2) × Fin (m + 2),
        cloneDistQ m q (ab.2, ab.1) * cloneMix R₀ R₁ L (ab.2, ab.1) z :=
    (Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun ab ↦ rfl)).symm
  have hterm : ∀ ab : Fin (m + 2) × Fin (m + 2),
      cloneDistQ m q (ab.2, ab.1) * cloneMix R₀ R₁ L (ab.2, ab.1) z =
        if 1 ≤ ab.1.val ∧ ab.1.val + ab.2.val ≤ m + 1 then
          F (ab.1.val + ab.2.val - 1) (ab.1.val - 1) else 0 := by
    rintro ⟨a, b⟩
    rw [cloneDistQ_mul_cloneMix]
    by_cases h : 1 ≤ a.val ∧ a.val + b.val ≤ m + 1
    · have h' : 1 ≤ a.val ∧ b.val + a.val ≤ m + 1 := ⟨h.1, by omega⟩
      simp only [ite_eq_left h, ite_eq_left h', hF]
      rw [show b.val + a.val - 1 = a.val + b.val - 1 by omega,
        show a.val + b.val - 1 - (a.val - 1) = b.val by omega]
    · have h' : ¬(1 ≤ a.val ∧ b.val + a.val ≤ m + 1) := fun h' ↦ h ⟨h'.1, by omega⟩
      simp only [ite_eq_right h, ite_eq_right h']
  rw [hswap, Finset.sum_congr rfl fun ab _ ↦ hterm ab, sum_pair_eq_sum_range]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k < c + 1 := Finset.mem_range.mp hk
  rw [hF]
  simp only
  rw [show c - (c + 1 - 1 - k) = k by omega, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Finset.mul_sum, (mem_powersetCard.mp hS).2]

end ClonePostProcessing

/-! ### The explicit post-processing kernel -/

section CloneKernel

variable {X Y : Type*}

/-- The FMT21 clone post-processing kernel for datasets $D, D'$ differing only in the first
record: given clone counts $(a, b)$ it outputs the shuffled report vector in which $a$ records
report from $R(D_0)$, $b$ records report from $R(D'_0)$, and the remaining records $i \ge 1$
report from their leftover distributions $L_{D_i}$ (`cloneLeftover`), averaging uniformly over
the clone positions. -/
noncomputable def clonePostProcessKernel {m : ℕ} (R : X → Y → ℝ) (ε₀ : ℝ)
    (D D' : Fin (m + 1) → X) : Fin (m + 2) × Fin (m + 2) → (Fin (m + 1) → Y) → ℝ :=
  cloneMix (R (D 0)) (R (D' 0)) (fun i ↦ cloneLeftover R ε₀ (D 0) (D' 0) (D i.succ))

/-- The clone post-processing kernel is a discrete Markov kernel. -/
theorem isDiscreteMarkovKernel_clonePostProcessKernel [Fintype Y] {m : ℕ} {R : X → Y → ℝ}
    {ε₀ : ℝ} (hR : IsDiscreteMarkovKernel R) (hLDP : IsPureLocalDP R ε₀) (hε₀ : 0 ≤ ε₀)
    (D D' : Fin (m + 1) → X) :
    IsDiscreteMarkovKernel (clonePostProcessKernel R ε₀ D D') :=
  isDiscreteMarkovKernel_cloneMix (hR _) (hR _)
    (fun _ ↦ isProbDist_cloneLeftover hR hLDP hε₀ _ _ _)

/-- **Exact post-processing reduction on $D$** (FMT21): post-processing the clone counts
`cloneDistP` by `clonePostProcessKernel` reproduces the shuffle mechanism on $D$. -/
theorem compKernel_cloneDistP_eq_shuffleKernel {m : ℕ} {R : X → Y → ℝ} {ε₀ : ℝ}
    (hLDP : IsPureLocalDP R ε₀) (D D' : Fin (m + 1) → X) :
    compKernel (fun _ : Unit ↦ cloneDistP m (Real.exp (-ε₀)))
      (clonePostProcessKernel R ε₀ D D') () = shuffleKernel (m + 1) R D := by
  funext z
  rw [compKernel_apply, shuffleKernel_eq_cons]
  exact sum_cloneDistP_mul_cloneMix _ _ _ _ _
    (fun i y ↦ cloneDecomposition_eq hLDP (D 0) (D' 0) (D i.succ) y) z

/-- **Exact post-processing reduction on $D'$** (FMT21): for datasets agreeing outside the first
record, post-processing the swapped clone counts `cloneDistQ` by the same kernel reproduces the
shuffle mechanism on $D'$. -/
theorem compKernel_cloneDistQ_eq_shuffleKernel {m : ℕ} {R : X → Y → ℝ} {ε₀ : ℝ}
    (hLDP : IsPureLocalDP R ε₀) {D D' : Fin (m + 1) → X} (hD : ∀ i : Fin m, D i.succ = D' i.succ) :
    compKernel (fun _ : Unit ↦ cloneDistQ m (Real.exp (-ε₀)))
      (clonePostProcessKernel R ε₀ D D') () = shuffleKernel (m + 1) R D' := by
  funext z
  rw [compKernel_apply, shuffleKernel_eq_cons]
  exact sum_cloneDistQ_mul_cloneMix _ _ _ _ _
    (fun i y ↦ by rw [← hD i]; exact cloneDecomposition_eq hLDP (D 0) (D' 0) (D i.succ) y) z

/-- Post-processing a pair of weight vectors by a common discrete Markov kernel: for every event
$E$, $\sum_{z \in E} (PK)(z) \le \gamma \sum_{z \in E} (QK)(z) + \sum_a (P_a - \gamma Q_a)_+$. -/
private lemma sum_mix_le {A Z : Type*} [Fintype A] [Fintype Z] {K : A → Z → ℝ}
    (hK : IsDiscreteMarkovKernel K) (P Q : A → ℝ) (γ : ℝ) (E : Finset Z) :
    ∑ z ∈ E, ∑ a, P a * K a z ≤
      γ * ∑ z ∈ E, ∑ a, Q a * K a z + ∑ a, max (P a - γ * Q a) 0 := by
  have h1 : ∑ z ∈ E, ∑ a, P a * K a z = ∑ a, P a * ∑ z ∈ E, K a z := by
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  have h2 : γ * ∑ z ∈ E, ∑ a, Q a * K a z = ∑ a, γ * Q a * ∑ z ∈ E, K a z := by
    rw [Finset.sum_comm, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have hk0 : 0 ≤ ∑ z ∈ E, K a z := hK.sum_finset_nonneg a E
  have hk1 : ∑ z ∈ E, K a z ≤ 1 := hK.sum_finset_le_one a E
  have hm : P a ≤ γ * Q a + max (P a - γ * Q a) 0 := by
    have := le_max_left (P a - γ * Q a) 0
    linarith
  have hm0 : 0 ≤ max (P a - γ * Q a) 0 := le_max_right _ _
  nlinarith [mul_le_mul_of_nonneg_right hm hk0, mul_le_mul_of_nonneg_left hk1 hm0]

/-- One-sided shuffle-privacy reduction to the clone pair for datasets differing only in the first
record. -/
private lemma sum_shuffleKernel_le_of_succ_eq [Fintype Y] {m : ℕ} {R : X → Y → ℝ} {ε₀ : ℝ}
    (hR : IsDiscreteMarkovKernel R) (hLDP : IsPureLocalDP R ε₀) (hε₀ : 0 ≤ ε₀)
    {D D' : Fin (m + 1) → X} (hD : ∀ i : Fin m, D i.succ = D' i.succ) (γ : ℝ)
    (E : Finset (Fin (m + 1) → Y)) :
    ∑ z ∈ E, shuffleKernel (m + 1) R D z ≤ γ * ∑ z ∈ E, shuffleKernel (m + 1) R D' z +
      ∑ ab, max (cloneDistP m (Real.exp (-ε₀)) ab - γ * cloneDistQ m (Real.exp (-ε₀)) ab) 0 := by
  have hP := congrFun (compKernel_cloneDistP_eq_shuffleKernel hLDP D D')
  have hQ := congrFun (compKernel_cloneDistQ_eq_shuffleKernel hLDP hD)
  simp only [compKernel_apply] at hP hQ
  calc ∑ z ∈ E, shuffleKernel (m + 1) R D z
      = ∑ z ∈ E, ∑ ab, cloneDistP m (Real.exp (-ε₀)) ab * clonePostProcessKernel R ε₀ D D' ab z :=
        Finset.sum_congr rfl fun z _ ↦ (hP z).symm
    _ ≤ _ := sum_mix_le (isDiscreteMarkovKernel_clonePostProcessKernel hR hLDP hε₀ D D') _ _ γ E
    _ = _ := by rw [Finset.sum_congr rfl fun z _ ↦ hQ z]

end CloneKernel

/-! ### Concentration of the clone counts -/

section Concentration

/-- Fair-coin Hoeffding bound via the moment generating function:
$\Pr_{A \sim \mathrm{Bin}(c, 1/2)}[A > c/2 + u] \le e^{-2 u^2 / c}$. -/
private lemma sum_binomPMF_half_gt_le {c : ℕ} (hc : 0 < c) {u : ℝ} (hu : 0 ≤ u) :
    ∑ k ∈ range (c + 1), (if (c : ℝ) / 2 + u < k then binomPMF c (1 / 2) k else 0) ≤
      Real.exp (-2 * u ^ 2 / c) := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  set t : ℝ := 4 * u / c with ht_def
  have ht : 0 ≤ t := by positivity
  have hcosh : (Real.exp t + 1) / 2 ≤ Real.exp (t / 2 + t ^ 2 / 8) := by
    have h1 : (Real.exp t + 1) / 2 = Real.exp (t / 2) * Real.cosh (t / 2) := by
      rw [Real.cosh_eq]
      have e1 : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by
        rw [← Real.exp_add]; ring_nf
      have e2 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
        rw [← Real.exp_add]; simp
      linear_combination (-1 / 2 : ℝ) * e1 - (1 / 2 : ℝ) * e2
    rw [h1, show t / 2 + t ^ 2 / 8 = t / 2 + (t / 2) ^ 2 / 2 by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq _) (Real.exp_pos _).le
  calc ∑ k ∈ range (c + 1), (if (c : ℝ) / 2 + u < k then binomPMF c (1 / 2) k else 0)
      ≤ ∑ k ∈ range (c + 1), Real.exp (t * (k - (c / 2 + u))) * binomPMF c (1 / 2) k := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hb := binomPMF_nonneg (k := c) (p := 1 / 2) (by norm_num) (by norm_num) k
        split_ifs with h
        · have : 1 ≤ Real.exp (t * (k - (c / 2 + u))) :=
            Real.one_le_exp (mul_nonneg ht (by linarith))
          nlinarith
        · exact mul_nonneg (Real.exp_pos _).le hb
    _ = Real.exp (-t * (c / 2 + u)) * ((Real.exp t + 1) / 2) ^ c := by
        rw [show (Real.exp t + 1) / 2 = Real.exp t / 2 + 1 / 2 by ring, add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' : k ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [binomPMF_half hk', show t * (k - (c / 2 + u)) = k * t + -t * (c / 2 + u) by ring,
          Real.exp_add, Real.exp_nat_mul]
        have h2 : (1 / 2 : ℝ) ^ c = (1 / 2) ^ k * (1 / 2) ^ (c - k) := by
          rw [← pow_add, Nat.add_sub_cancel' hk']
        rw [h2]
        simp only [div_pow, one_pow]
        ring
    _ ≤ Real.exp (-t * (c / 2 + u)) * Real.exp (t / 2 + t ^ 2 / 8) ^ c :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcosh c) (Real.exp_pos _).le
    _ = Real.exp (-2 * u ^ 2 / c) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        rw [ht_def]
        field_simp
        ring

/-- Multiplicative Chernoff lower tail for the clone count:
$\Pr_{C \sim \mathrm{Bin}(m, q)}[C < mq/2] \le e^{-mq/8}$. -/
private lemma sum_binomPMF_lt_half_le {m : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∑ c ∈ range (m + 1), (if (c : ℝ) < (m : ℝ) * q / 2 then binomPMF m q c else 0) ≤
      Real.exp (-((m : ℝ) * q) / 8) := by
  set p : unitInterval := ⟨q, hq0, hq1⟩
  have hp : (p : ℝ) = q := rfl
  have h := ProbabilityTheory.binomial_real_le_one_sub_mul_le_exp m p (δ := 1 / 2) (by norm_num)
  have hnn : 0 ≤ (1 - 1 / 2 : ℝ) * ((p : ℝ) * m) := by rw [hp]; positivity
  have hset : {k : ℕ | (k : ℝ) ≤ (1 - 1 / 2) * ((p : ℝ) * m)} =
      Set.Iic ⌊(1 - 1 / 2 : ℝ) * ((p : ℝ) * m)⌋₊ := by
    ext k
    exact (Nat.le_floor_iff hnn).symm
  rw [hset, ProbabilityTheory.binomial_real_Iic_eq_sum] at h
  calc ∑ c ∈ range (m + 1), (if (c : ℝ) < (m : ℝ) * q / 2 then binomPMF m q c else 0)
      ≤ ∑ c ∈ range (⌊(1 - 1 / 2 : ℝ) * ((p : ℝ) * m)⌋₊ + 1), binomPMF m q c := by
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun c hc ↦ ?_)
          (fun c _ _ ↦ binomPMF_nonneg hq0 hq1 c)
        simp only [Finset.mem_filter, Finset.mem_range] at hc ⊢
        have : c ≤ ⌊(1 - 1 / 2 : ℝ) * ((p : ℝ) * m)⌋₊ :=
          (Nat.le_floor_iff hnn).mpr (by rw [hp]; linarith)
        omega
    _ ≤ Real.exp (-((p : ℝ) * m) * (1 / 2) ^ 2 / 2) := h
    _ = Real.exp (-((m : ℝ) * q) / 8) := by rw [hp]; ring_nf

end Concentration

/-! ### The FMT21 privacy amplification theorem -/

section Amplification

/-- The FMT21 amplified privacy parameter
$\varepsilon(n, \varepsilon_0, \delta) = \log\bigl(1 + 8 \sqrt{\log(2/\delta) / ((n - 1)
e^{-\varepsilon_0})} + 8 / ((n - 1) e^{-\varepsilon_0})\bigr)$. -/
@[expose] noncomputable def fmt21Eps (n : ℕ) (ε₀ δ : ℝ) : ℝ :=
  Real.log (1 + 8 * Real.sqrt (Real.log (2 / δ) / ((n - 1 : ℝ) * Real.exp (-ε₀))) +
    8 / ((n - 1 : ℝ) * Real.exp (-ε₀)))

/-- Unfolding formula for `fmt21Eps`. -/
lemma fmt21Eps_def (n : ℕ) (ε₀ δ : ℝ) :
    fmt21Eps n ε₀ δ = Real.log (1 + 8 * Real.sqrt (Real.log (2 / δ) /
      ((n - 1 : ℝ) * Real.exp (-ε₀))) + 8 / ((n - 1 : ℝ) * Real.exp (-ε₀))) := rfl

/-- Elementary upper bound
$\varepsilon(n, \varepsilon_0, \delta) \le 8 \sqrt{\log(2/\delta) / ((n - 1) e^{-\varepsilon_0})} +
8 / ((n - 1) e^{-\varepsilon_0})$ for $n \ge 2$. -/
theorem fmt21Eps_le {n : ℕ} (hn : 1 < n) (ε₀ δ : ℝ) :
    fmt21Eps n ε₀ δ ≤ 8 * Real.sqrt (Real.log (2 / δ) / ((n - 1 : ℝ) * Real.exp (-ε₀))) +
      8 / ((n - 1 : ℝ) * Real.exp (-ε₀)) := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hμ : 0 < ((n : ℝ) - 1) * Real.exp (-ε₀) := mul_pos (by linarith) (Real.exp_pos _)
  have h := Real.log_le_sub_one_of_pos (x := 1 + 8 * Real.sqrt (Real.log (2 / δ) /
    ((n - 1 : ℝ) * Real.exp (-ε₀))) + 8 / ((n - 1 : ℝ) * Real.exp (-ε₀))) (by positivity)
  rw [fmt21Eps_def]
  linarith

/-- Away from the lower tail of the clone count, a fair-coin deviation at most
$\sqrt{c \log(2/\delta)/2}$ keeps the clone likelihood ratio below $e^{\varepsilon}$. -/
private lemma le_mul_of_le_half_add {c k : ℕ} (hk : k ≤ c) {L μ γ : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    (hLμ : 16 * L ≤ μ) (hcμ : μ / 2 ≤ c) (hγ : γ = 1 + 8 * Real.sqrt (L / μ) + 8 / μ)
    (hku : (k : ℝ) ≤ c / 2 + Real.sqrt (c * L / 2)) : (k : ℝ) + 1 ≤ γ * ((c - k : ℕ) : ℝ) := by
  have hc : (0 : ℝ) < c := by linarith
  set u := Real.sqrt (c * L / 2) with hu_def
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu4 : u ≤ c / 4 := by
    rw [hu_def, Real.sqrt_le_left (by positivity)]
    nlinarith
  have hsq : u ≤ c * Real.sqrt (L / μ) := by
    have h1 : c * L / 2 ≤ (c : ℝ) ^ 2 * (L / μ) := by
      rw [show (c : ℝ) ^ 2 * (L / μ) = c * L * (c / μ) by ring]
      have : (1 / 2 : ℝ) ≤ c / μ := by rw [le_div_iff₀ hμ]; linarith
      nlinarith [mul_pos hc hL]
    calc u ≤ Real.sqrt ((c : ℝ) ^ 2 * (L / μ)) := Real.sqrt_le_sqrt h1
      _ = c * Real.sqrt (L / μ) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le]
  have h8 : 4 ≤ 8 / μ * c := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
    linarith
  have hg : 8 * u + 4 ≤ (γ - 1) * c := by
    rw [hγ]
    nlinarith
  have hγ1 : 0 ≤ γ + 1 := by
    rw [hγ]
    have := Real.sqrt_nonneg (L / μ)
    have : 0 < 8 / μ := by positivity
    linarith
  have hmain : 2 * u + 1 ≤ (γ - 1) * (c / 2 - u) := by
    have hcu : 0 ≤ c / 2 - u := by linarith
    rw [← mul_le_mul_iff_of_pos_right hc]
    nlinarith [mul_le_mul_of_nonneg_right hg hcu, mul_nonneg (by linarith : 0 ≤ 2 * u + 1)
      (by linarith : 0 ≤ (c : ℝ) - 4 * u)]
  rw [Nat.cast_sub hk]
  nlinarith [mul_le_mul_of_nonneg_left hku hγ1]

/-- **Clone-pair hockey-stick bound (discrete form)**: under
$16 \log(2/\delta) \le m e^{-\varepsilon_0}$, the positive part of
$P - e^{\varepsilon} Q$ for the clone count distributions has total mass at most $\delta$. -/
theorem sum_max_cloneDistP_sub_le {m : ℕ} {ε₀ δ : ℝ} (hε₀ : 0 ≤ ε₀) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hRegime : 16 * Real.log (2 / δ) ≤ (m : ℝ) * Real.exp (-ε₀)) :
    ∑ ab, max (cloneDistP m (Real.exp (-ε₀)) ab -
      Real.exp (fmt21Eps (m + 1) ε₀ δ) * cloneDistQ m (Real.exp (-ε₀)) ab) 0 ≤ δ := by
  set q := Real.exp (-ε₀) with hq_def
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  set L := Real.log (2 / δ) with hL_def
  have hL : 0 < L := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
  set μ := (m : ℝ) * q with hμ_def
  have hμ : 0 < μ := by linarith
  set γ := Real.exp (fmt21Eps (m + 1) ε₀ δ) with hγ_def
  have hcast : (((m + 1 : ℕ) : ℝ) - 1) = m := by push_cast; ring
  have hγ : γ = 1 + 8 * Real.sqrt (L / μ) + 8 / μ := by
    rw [hγ_def, fmt21Eps_def, hcast, ← hq_def, ← hμ_def, ← hL_def]
    have h8 : 0 < 8 / μ := div_pos (by norm_num) hμ
    have hs := Real.sqrt_nonneg (L / μ)
    exact Real.exp_log (by linarith)
  have hγ0 : 0 ≤ γ := (Real.exp_pos _).le
  have hP := isProbDist_cloneDistP m hq0 hq1
  have hQ := isProbDist_cloneDistQ m hq0 hq1
  -- Step 1: the positive part is supported on the bad event `γ b < a`.
  have hpt : ∀ ab : Fin (m + 2) × Fin (m + 2), max (cloneDistP m q ab - γ * cloneDistQ m q ab) 0 ≤
      if γ * (ab.2.val : ℝ) < ab.1.val then cloneDistP m q ab else 0 := by
    rintro ⟨a, b⟩
    have hQ0 := hQ.nonneg (a, b)
    split_ifs with hbad
    · exact max_le (by nlinarith) (hP.nonneg _)
    · refine max_le ?_ le_rfl
      by_cases hv : 1 ≤ a.val ∧ a.val + b.val ≤ m + 1
      · by_cases hb : 1 ≤ b.val
        · have hr := cloneDistP_eq_ratio_mul_cloneDistQ m q hv.1 hb hv.2
          have hb' : (0 : ℝ) < b.val := by exact_mod_cast hb
          replace hbad := not_lt.mp hbad
          have : (b.val : ℝ) * cloneDistP m q (a, b) ≤
              (b.val : ℝ) * (γ * cloneDistQ m q (a, b)) := by
            rw [hr]; nlinarith
          have := le_of_mul_le_mul_left this hb'
          linarith
        · exfalso
          have hb0 : b.val = 0 := by omega
          have ha : (1 : ℝ) ≤ a.val := by exact_mod_cast hv.1
          rw [hb0] at hbad
          push_cast at hbad
          linarith
      · simp only [cloneDistP_def, ite_eq_right hv]
        nlinarith
  -- Step 2: reindex the bad-event mass by `(c, k)`.
  set F : ℕ → ℕ → ℝ := fun c k ↦
    if γ * ((c - k : ℕ) : ℝ) < ((k + 1 : ℕ) : ℝ) then binomPMF m q c * binomPMF c (1 / 2) k else 0
    with hF
  have hbad : ∑ ab : Fin (m + 2) × Fin (m + 2),
      (if γ * (ab.2.val : ℝ) < ab.1.val then cloneDistP m q ab else 0) =
      ∑ c ∈ range (m + 1), ∑ k ∈ range (c + 1), F c k := by
    rw [← sum_pair_eq_sum_range m F]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    by_cases hv : 1 ≤ ab.1.val ∧ ab.1.val + ab.2.val ≤ m + 1
    · have e1 : ab.1.val + ab.2.val - 1 - (ab.1.val - 1) = ab.2.val := by omega
      have e2 : ab.1.val - 1 + 1 = ab.1.val := by omega
      simp only [hF, cloneDistP_def, ite_eq_left hv, e1, e2]
    · simp [cloneDistP_def, hv]
  -- Step 3: concentration.
  have hhalf : Real.exp (-L) = δ / 2 := by
    rw [Real.exp_neg, hL_def, Real.exp_log (by positivity)]
    field_simp
  have hτ : ∀ c ∈ range (m + 1), ∑ k ∈ range (c + 1), F c k ≤
      binomPMF m q c * ((if (c : ℝ) < μ / 2 then 1 else 0) + δ / 2) := by
    intro c _
    have hbc := binomPMF_nonneg (k := m) hq0 hq1 c
    have hsum : ∑ k ∈ range (c + 1), F c k =
        binomPMF m q c * ∑ k ∈ range (c + 1),
          (if γ * ((c - k : ℕ) : ℝ) < ((k + 1 : ℕ) : ℝ) then binomPMF c (1 / 2) k else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [hF]
      split_ifs <;> simp
    rw [hsum]
    refine mul_le_mul_of_nonneg_left ?_ hbc
    by_cases hcμ : (c : ℝ) < μ / 2
    · rw [ite_eq_left hcμ]
      calc _ ≤ ∑ k ∈ range (c + 1), binomPMF c (1 / 2) k := Finset.sum_le_sum fun k _ ↦ by
            split_ifs
            · exact le_rfl
            · exact binomPMF_nonneg (by norm_num) (by norm_num) k
        _ = 1 := sum_binomPMF c (1 / 2)
        _ ≤ 1 + δ / 2 := by linarith
    · rw [ite_eq_right hcμ, zero_add]
      replace hcμ := not_lt.mp hcμ
      have hc0 : 0 < c := by
        have : (0 : ℝ) < c := by linarith
        exact_mod_cast this
      have hc' : (0 : ℝ) < c := by exact_mod_cast hc0
      calc _ ≤ ∑ k ∈ range (c + 1),
            (if (c : ℝ) / 2 + Real.sqrt (c * L / 2) < k then binomPMF c (1 / 2) k else 0) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hkc : k ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            by_cases hb : γ * ((c - k : ℕ) : ℝ) < ((k + 1 : ℕ) : ℝ)
            · have hgt : (c : ℝ) / 2 + Real.sqrt (c * L / 2) < k := by
                by_contra hle
                replace hle := not_lt.mp hle
                have := le_mul_of_le_half_add hkc hL hμ (by linarith) hcμ hγ hle
                push_cast at hb
                linarith
              rw [ite_eq_left hb, ite_eq_left hgt]
            · rw [ite_eq_right hb]
              split_ifs
              · exact binomPMF_nonneg (by norm_num) (by norm_num) k
              · exact le_rfl
        _ ≤ Real.exp (-2 * Real.sqrt (c * L / 2) ^ 2 / c) :=
            sum_binomPMF_half_gt_le hc0 (Real.sqrt_nonneg _)
        _ = δ / 2 := by
            rw [Real.sq_sqrt (by positivity), ← hhalf]
            congr 1
            field_simp
  have hlow := sum_binomPMF_lt_half_le (m := m) hq0 hq1
  have hexp : Real.exp (-μ / 8) ≤ δ / 2 := by
    rw [← hhalf]
    exact Real.exp_le_exp.mpr (by linarith)
  calc ∑ ab, max (cloneDistP m q ab - γ * cloneDistQ m q ab) 0
      ≤ ∑ ab : Fin (m + 2) × Fin (m + 2),
          (if γ * (ab.2.val : ℝ) < ab.1.val then cloneDistP m q ab else 0) :=
        Finset.sum_le_sum fun ab _ ↦ hpt ab
    _ = ∑ c ∈ range (m + 1), ∑ k ∈ range (c + 1), F c k := hbad
    _ ≤ ∑ c ∈ range (m + 1), binomPMF m q c * ((if (c : ℝ) < μ / 2 then 1 else 0) + δ / 2) :=
        Finset.sum_le_sum hτ
    _ = ∑ c ∈ range (m + 1), (if (c : ℝ) < μ / 2 then binomPMF m q c else 0) +
          δ / 2 * ∑ c ∈ range (m + 1), binomPMF m q c := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        split_ifs <;> ring
    _ ≤ δ / 2 + δ / 2 * 1 := by
        rw [sum_binomPMF]
        have : ∑ c ∈ range (m + 1), (if (c : ℝ) < μ / 2 then binomPMF m q c else 0) ≤ δ / 2 :=
          hlow.trans (by rw [neg_div] at hexp ⊢; exact hexp)
        linarith
    _ = δ := by ring

/-- **Clone-pair hockey-stick bound** (FMT21): under
$16 \log(2/\delta) \le m e^{-\varepsilon_0}$, the hockey-stick divergence of order
$e^{\varepsilon}$ between the clone count distributions is at most $\delta$. -/
theorem hockeyStickDivReal_cloneDistP_cloneDistQ_le {m : ℕ} {ε₀ δ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hRegime : 16 * Real.log (2 / δ) ≤ (m : ℝ) * Real.exp (-ε₀)) :
    hockeyStickDivReal (Real.exp (fmt21Eps (m + 1) ε₀ δ))
      (isProbDist_cloneDistP m (Real.exp_pos (-ε₀)).le
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hε₀))).toPMF.toMeasure
      (isProbDist_cloneDistQ m (Real.exp_pos (-ε₀)).le
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hε₀))).toPMF.toMeasure ≤ δ := by
  have hsum := sum_max_cloneDistP_sub_le hε₀ hδ0 hδ1 hRegime
  set γ := Real.exp (fmt21Eps (m + 1) ε₀ δ) with hγ_def
  have hγ1 : 1 ≤ γ := by
    have hL : 0 < Real.log (2 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
    have hμ : 0 < (m : ℝ) * Real.exp (-ε₀) := by linarith
    have hcast : (((m + 1 : ℕ) : ℝ) - 1) = m := by push_cast; ring
    rw [hγ_def]
    refine Real.one_le_exp ?_
    rw [fmt21Eps_def, hcast]
    refine Real.log_nonneg ?_
    have h8 := div_pos (by norm_num : (0 : ℝ) < 8) hμ
    have hs := Real.sqrt_nonneg (Real.log (2 / δ) / ((m : ℝ) * Real.exp (-ε₀)))
    linarith
  rw [DiffPrivacyInterop.hockeyStickDivReal_le_iff_forall_measurableSet hγ1]
  intro E _
  rw [IsProbDist.measureReal_toMeasure_toPMF_eq_sum, IsProbDist.measureReal_toMeasure_toPMF_eq_sum]
  calc ∑ ab, E.indicator (cloneDistP m (Real.exp (-ε₀))) ab
      ≤ ∑ ab, (γ * E.indicator (cloneDistQ m (Real.exp (-ε₀))) ab +
          max (cloneDistP m (Real.exp (-ε₀)) ab - γ * cloneDistQ m (Real.exp (-ε₀)) ab) 0) :=
        Finset.sum_le_sum fun ab _ ↦ by
          by_cases hab : ab ∈ E
          · simp only [Set.indicator_of_mem hab]
            linarith [le_max_left (cloneDistP m (Real.exp (-ε₀)) ab -
              γ * cloneDistQ m (Real.exp (-ε₀)) ab) 0]
          · simp only [Set.indicator_of_notMem hab, mul_zero, zero_add]
            exact le_max_right _ _
    _ ≤ γ * ∑ ab, E.indicator (cloneDistQ m (Real.exp (-ε₀))) ab + δ := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        linarith

/-- **FMT21 privacy amplification by shuffling (discrete form)**: if $R$ is an
$\varepsilon_0$-pure locally differentially private randomizer and
$16 \log(2/\delta) \le (n - 1) e^{-\varepsilon_0}$, then the shuffle mechanism is
$(\varepsilon(n, \varepsilon_0, \delta), \delta)$-differentially private. -/
theorem isApproxDP_shuffleKernel_fmt21 {X Y : Type*} [Fintype Y] {n : ℕ} {R : X → Y → ℝ}
    {ε₀ δ : ℝ} (hR : IsDiscreteMarkovKernel R) (hLDP : IsPureLocalDP R ε₀) (hε₀ : 0 ≤ ε₀)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hRegime : 16 * Real.log (2 / δ) ≤ ((n : ℝ) - 1) * Real.exp (-ε₀)) :
    IsApproxDP AdjacentDatasets (shuffleKernel n R) (fmt21Eps n ε₀ δ) δ := by
  have hL : 0 < Real.log (2 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
  rcases n with _ | m
  · exfalso
    push_cast at hRegime
    linarith [Real.exp_pos (-ε₀)]
  have hReg : 16 * Real.log (2 / δ) ≤ (m : ℝ) * Real.exp (-ε₀) := by
    have : (((m + 1 : ℕ) : ℝ) - 1) = m := by push_cast; ring
    rwa [this] at hRegime
  rw [isApproxDP_iff]
  intro D D' hAdj E
  obtain ⟨i₀, hi₀⟩ := (adjacentDatasets_iff D D').mp hAdj
  set σ := Equiv.swap (0 : Fin (m + 1)) i₀ with hσ
  have hD : ∀ i : Fin m, (D ∘ σ) i.succ = (D' ∘ σ) i.succ := by
    intro i
    refine hi₀ _ ?_
    simp only [hσ, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · exact absurd h1 (Fin.succ_ne_zero i)
    · rw [← h2]; exact (Fin.succ_ne_zero i).symm
    · exact h2
  have h := sum_shuffleKernel_le_of_succ_eq hR hLDP hε₀ hD (Real.exp (fmt21Eps (m + 1) ε₀ δ)) E
  simp only [shuffleKernel_comp_perm] at h
  linarith [sum_max_cloneDistP_sub_le hε₀ hδ0 hδ1 hReg]

/-- **FMT21 privacy amplification by shuffling (measure-theoretic form)**: under the hypotheses of
`isApproxDP_shuffleKernel_fmt21`, the shuffle mechanism is
$(\varepsilon(n, \varepsilon_0, \delta), \delta)$-differentially private as a measure-valued
learning rule. -/
theorem isDifferentiallyPrivate_shuffleKernel_fmt21 {X Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {n : ℕ} {R : X → Y → ℝ} {ε₀ δ : ℝ}
    (hR : IsDiscreteMarkovKernel R) (hLDP : IsPureLocalDP R ε₀) (hε₀ : 0 ≤ ε₀)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hRegime : 16 * Real.log (2 / δ) ≤ ((n : ℝ) - 1) * Real.exp (-ε₀)) :
    IsDifferentiallyPrivate (isDiscreteMarkovKernel_shuffleKernel (n := n) hR).toMeasure
      (fmt21Eps n ε₀ δ) δ :=
  (isApproxDP_shuffleKernel_fmt21 hR hLDP hε₀ hδ0 hδ1 hRegime).isDifferentiallyPrivate_toMeasure _

/-- **Non-vacuity and strict amplification witness**: shuffling $2049$ reports of Warner's
randomized response with $p = 1/3$ (which is exactly $\log 2$-locally private) is
$(\log(161/128), 2/e)$-differentially private, and $\log(161/128) < \log 2$. -/
theorem isApproxDP_shuffleKernel_randomizedResponseKernel :
    IsApproxDP AdjacentDatasets (shuffleKernel 2049 (randomizedResponseKernel (1 / 3) (2 / 3)))
        (Real.log (161 / 128)) (2 * Real.exp (-1)) ∧
      fmt21Eps 2049 (Real.log 2) (2 * Real.exp (-1)) = Real.log (161 / 128) ∧
      Real.log (161 / 128) < Real.log 2 := by
  have h1 : Real.log (2 / (2 * Real.exp (-1))) = 1 := by
    rw [show 2 / (2 * Real.exp (-1)) = Real.exp 1 by rw [Real.exp_neg]; field_simp]
    exact Real.log_exp 1
  have h2 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hcast : ((2049 : ℕ) : ℝ) - 1 = 2048 := by norm_num
  have hEps : fmt21Eps 2049 (Real.log 2) (2 * Real.exp (-1)) = Real.log (161 / 128) := by
    rw [fmt21Eps_def, h1, h2, hcast]
    have h3 : Real.sqrt (1 / (2048 * (1 / 2))) = 1 / 32 := by
      rw [show (1 : ℝ) / (2048 * (1 / 2)) = (1 / 32) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [h3]
    norm_num
  have hδ1 : 2 * Real.exp (-1) < 1 := by
    have he : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 1)]
    exact he
  have hLDP : IsPureLocalDP (randomizedResponseKernel (1 / 3) (2 / 3)) (Real.log 2) := by
    have h := isPureLocalDP_randomizedResponseKernel_symm (p := 1 / 3) (by norm_num) (by norm_num)
    rwa [show (1 - 1 / 3 : ℝ) / (1 / 3) = 2 by norm_num,
      show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at h
  have hR : IsDiscreteMarkovKernel (randomizedResponseKernel (1 / 3) (2 / 3)) :=
    isDiscreteMarkovKernel_randomizedResponseKernel (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  refine ⟨?_, hEps, Real.log_lt_log (by norm_num) (by norm_num)⟩
  rw [← hEps]
  refine isApproxDP_shuffleKernel_fmt21 hR hLDP (Real.log_nonneg (by norm_num)) (by positivity)
    hδ1 ?_
  rw [h1, h2, hcast]
  norm_num

end Amplification

end PaperLib.InformationTheory.DifferentialPrivacy.ShuffleAmplification
