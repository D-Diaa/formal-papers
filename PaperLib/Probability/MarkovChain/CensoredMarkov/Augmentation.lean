module

public import PaperLib.Probability.MarkovChain.CensoredMarkov.Basic
public import PaperLib.Probability.MarkovChain.CensoredMarkov.StochasticOrder

/-!
# Column Augmentations, Stochastic Bracketing, and Threshold-Monotone Truncations

This module develops last-column and first-column augmentations of finite principal submatrices of
countable-state row-stochastic matrices on $\mathbb{N}$ and proves their stochastic bracketing and
stationary comparison properties with respect to the censored Markov chain:

1. **Principal submatrix and row-stochasticity of column augmentations**: the $(\alpha + 1) \times
   (\alpha + 1)$ principal submatrix `PaperLib.ProbabilityTheory.principalSubmatrix`
   ($Q_{\mathcal{A}, \mathcal{A}}$), substochastic row-sum bounds
   (`PaperLib.ProbabilityTheory.sum_principalSubmatrix_le_one`), exact exterior-tail representation
   of the row deficit (`PaperLib.ProbabilityTheory.rowDeficit_principalSubmatrix_eq_tsum`), and
   row-stochasticity of $\underline{Q}^{\mathcal{A}}$
   (`PaperLib.ProbabilityTheory.isStochasticMatrix_firstColAugment_principalSubmatrix`) and
   $\overline{Q}^{\mathcal{A}}$
   (`PaperLib.ProbabilityTheory.isStochasticMatrix_lastColAugment_principalSubmatrix`).
2. **Stochastic bracketing of the censored chain**: two-sided strong stochastic dominance
   $\underline{Q}^{\mathcal{A}} \le_{\mathrm{st}} Q^{\mathcal{A}} \le_{\mathrm{st}}
   \overline{Q}^{\mathcal{A}}$ via
   `PaperLib.ProbabilityTheory.firstColAugment_matrixStochLe_censoredMatrix` and
   `PaperLib.ProbabilityTheory.censoredMatrix_matrixStochLe_lastColAugment`.
3. **Infinite tail-monotonicity criterion and stationary bounds**: exact tail-sum identities
   `PaperLib.ProbabilityTheory.tailSum_lastColAugment_eq_one_sub` and
   `PaperLib.ProbabilityTheory.tailSum_lastColAugment_eq_tsum`, the equivalence
   `PaperLib.ProbabilityTheory.isStochMonotone_lastColAugment_iff` characterizing stochastic
   monotonicity of $\overline{Q}^{\mathcal{A}}$ via infinite upper tails of $Q$, and stationary
   stochastic dominance $\pi^{(\alpha)} \le_{\mathrm{st}} \pi_u$ under Cesàro convergence
   (`PaperLib.ProbabilityTheory.censoredStationaryDist_vecStochLe_of_tendsto_cesaro`) and unichain
   structure (`PaperLib.ProbabilityTheory.censoredStationaryDist_vecStochLe_of_isUnichain`).
4. **First-column augmentation counterexample and infinite-state positive witness**: the
   deterministic-arrival unit-step threshold queue `PaperLib.ProbabilityTheory.thresholdUnitQueue`,
   proof that $s(i + 1) \le s(i) + 1$ implies infinite tail-monotonicity for every
   $\alpha \in \mathbb{N}$ (`PaperLib.ProbabilityTheory.tsum_thresholdUnitQueue_le_of_le`,
   `PaperLib.ProbabilityTheory.isStochMonotone_lastColAugment_thresholdUnitQueue`), failure of
   stochastic monotonicity for $\underline{Q}^{\mathcal{A}}$ when $\alpha = 1$ and $s \equiv 0$
   (`PaperLib.ProbabilityTheory.not_isStochMonotone_firstColAugment_thresholdUnitQueue`), and an
   explicit infinite-state witness on `PaperLib.ProbabilityTheory.geomResetMatrix`.

## Main declarations

* `PaperLib.ProbabilityTheory.principalSubmatrix`,
  `PaperLib.ProbabilityTheory.principalSubmatrix_def`,
  `PaperLib.ProbabilityTheory.principalSubmatrix_apply`,
  `PaperLib.ProbabilityTheory.sum_principalSubmatrix_le_one`,
  `PaperLib.ProbabilityTheory.rowDeficit_principalSubmatrix_eq_tsum`,
  `PaperLib.ProbabilityTheory.isStochasticMatrix_firstColAugment_principalSubmatrix`,
  `PaperLib.ProbabilityTheory.isStochasticMatrix_lastColAugment_principalSubmatrix`.
* `PaperLib.ProbabilityTheory.firstColAugment_matrixStochLe_censoredMatrix`,
  `PaperLib.ProbabilityTheory.censoredMatrix_matrixStochLe_lastColAugment`.
* `PaperLib.ProbabilityTheory.tailSum_lastColAugment_eq_one_sub`,
  `PaperLib.ProbabilityTheory.tailSum_lastColAugment_eq_tsum`,
  `PaperLib.ProbabilityTheory.isStochMonotone_lastColAugment_iff`,
  `PaperLib.ProbabilityTheory.censoredStationaryDist_vecStochLe_of_tendsto_cesaro`,
  `PaperLib.ProbabilityTheory.censoredStationaryDist_vecStochLe_of_isUnichain`,
  `PaperLib.ProbabilityTheory.censoredStationaryDist_vecStochLe_of_isIrreducible`.
* `PaperLib.ProbabilityTheory.thresholdUnitQueue`,
  `PaperLib.ProbabilityTheory.thresholdUnitQueue_def`,
  `PaperLib.ProbabilityTheory.thresholdUnitQueue_apply`,
  `PaperLib.ProbabilityTheory.isStochasticMatrix_thresholdUnitQueue`,
  `PaperLib.ProbabilityTheory.tsum_thresholdUnitQueue_eq`,
  `PaperLib.ProbabilityTheory.tsum_thresholdUnitQueue_mono`,
  `PaperLib.ProbabilityTheory.tsum_thresholdUnitQueue_le_of_le`,
  `PaperLib.ProbabilityTheory.isStochMonotone_lastColAugment_thresholdUnitQueue`,
  `PaperLib.ProbabilityTheory.not_isStochMonotone_firstColAugment_thresholdUnitQueue`,
  `PaperLib.ProbabilityTheory.exists_tailMono_not_isStochMonotone_firstColAugment`,
  `PaperLib.ProbabilityTheory.censoredStationaryDist_vecStochLe_geomResetMatrix`.

## References

* Yiqiang Q. Zhao and Daniel Liu, *The censored Markov chain and the best augmentation*,
  Journal of Applied Probability (1996), `doi:10.1017/s0021900200100063`.
* Sean P. Meyn and Richard L. Tweedie, *Markov Chains and Stochastic Stability*,
  Springer (1993), `doi:10.1007/978-1-4471-3267-7`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators Matrix Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Principal Submatrix and Row-Stochasticity of Augmentations -/

section PrincipalSubmatrix

/-- The $(\alpha + 1) \times (\alpha + 1)$ principal submatrix $Q_{\mathcal{A}, \mathcal{A}}$ of
a matrix $Q : \mathbb{N} \to \mathbb{N} \to \mathbb{R}$ on $\mathcal{A} = \{0, \dots, \alpha\}$. -/
def principalSubmatrix (Q : ℕ → ℕ → ℝ) (α : ℕ) :
    Matrix (Fin (α + 1)) (Fin (α + 1)) ℝ :=
  Matrix.of fun i j ↦ Q i.val j.val

/-- Definitional equality for `PaperLib.ProbabilityTheory.principalSubmatrix`. -/
lemma principalSubmatrix_def (Q : ℕ → ℕ → ℝ) (α : ℕ) :
    principalSubmatrix Q α = Matrix.of fun i j ↦ Q i.val j.val := by
  rfl

/-- Entrywise evaluation of `PaperLib.ProbabilityTheory.principalSubmatrix`. -/
@[simp, grind =]
lemma principalSubmatrix_apply (Q : ℕ → ℕ → ℝ) (α : ℕ) (i j : Fin (α + 1)) :
    principalSubmatrix Q α i j = Q i.val j.val := by
  rfl

private lemma sum_add_tsum_split_nat {f : ℕ → ℝ} (α : ℕ) (hf : Summable f) :
    (∑ j : Fin (α + 1), f j.val) + ∑' a : ℕ, f (α + 1 + a) = ∑' v : ℕ, f v := by
  have h := hf.sum_add_tsum_nat_add (α + 1)
  rw [← Fin.sum_univ_eq_sum_range f (α + 1)] at h
  simpa [Nat.add_comm] using h

private lemma summable_nat_add_shifted_aug {f : ℕ → ℝ} (α : ℕ) (hf : Summable f) :
    Summable (fun a : ℕ ↦ f (α + 1 + a)) := by
  have h := (summable_nat_add_iff (α + 1)).mpr hf
  simpa [Nat.add_comm] using h

/-- Every row sum of `PaperLib.ProbabilityTheory.principalSubmatrix Q α` is at most $1$ when $Q$
is row-stochastic on $\mathbb{N}$. -/
lemma sum_principalSubmatrix_le_one {Q : ℕ → ℕ → ℝ} (hQ : Kernel.IsStochasticMatrix Q)
    (α : ℕ) (i : Fin (α + 1)) :
    ∑ j : Fin (α + 1), principalSubmatrix Q α i j ≤ 1 := by
  have hsplit := sum_add_tsum_split_nat α (hQ.summable i.val)
  rw [hQ.tsum_eq_one i.val] at hsplit
  have htail : 0 ≤ ∑' a : ℕ, Q i.val (α + 1 + a) :=
    tsum_nonneg fun a ↦ hQ.nonneg i.val (α + 1 + a)
  simp only [principalSubmatrix_apply]
  linarith

/-- For a row-stochastic matrix $Q$ on $\mathbb{N}$, the row deficit of
`PaperLib.ProbabilityTheory.principalSubmatrix Q α` at row $i$ equals the exterior tail sum
$\sum_{a = 0}^{\infty} Q(i.\mathrm{val}, \alpha + 1 + a)$. -/
lemma rowDeficit_principalSubmatrix_eq_tsum {Q : ℕ → ℕ → ℝ}
    (hQ : Kernel.IsStochasticMatrix Q) (α : ℕ) (i : Fin (α + 1)) :
    rowDeficit (principalSubmatrix Q α) i = ∑' a : ℕ, Q i.val (α + 1 + a) := by
  have hsplit := sum_add_tsum_split_nat α (hQ.summable i.val)
  rw [hQ.tsum_eq_one i.val] at hsplit
  rw [rowDeficit_apply]
  simp only [principalSubmatrix_apply]
  linarith

/-- For any row-stochastic matrix $Q$ on $\mathbb{N}$ and truncation threshold $\alpha \in
\mathbb{N}$, the first-column augmentation $\underline{Q}^{\mathcal{A}}$ of its principal
submatrix is row-stochastic on $\mathrm{Fin}(\alpha + 1)$. -/
theorem isStochasticMatrix_firstColAugment_principalSubmatrix {Q : ℕ → ℕ → ℝ}
    (hQ : Kernel.IsStochasticMatrix Q) (α : ℕ) :
    IsStochasticMatrix (firstColAugment (principalSubmatrix Q α)) :=
  isStochasticMatrix_firstColAugment (fun i j ↦ hQ.nonneg i.val j.val)
    (sum_principalSubmatrix_le_one hQ α)

/-- For any row-stochastic matrix $Q$ on $\mathbb{N}$ and truncation threshold $\alpha \in
\mathbb{N}$, the last-column augmentation $\overline{Q}^{\mathcal{A}}$ of its principal
submatrix is row-stochastic on $\mathrm{Fin}(\alpha + 1)$. -/
theorem isStochasticMatrix_lastColAugment_principalSubmatrix {Q : ℕ → ℕ → ℝ}
    (hQ : Kernel.IsStochasticMatrix Q) (α : ℕ) :
    IsStochasticMatrix (lastColAugment (principalSubmatrix Q α)) :=
  isStochasticMatrix_lastColAugment (fun i j ↦ hQ.nonneg i.val j.val)
    (sum_principalSubmatrix_le_one hQ α)

end PrincipalSubmatrix

/-! ### 2. Stochastic Bracketing of the Censored Chain -/

section StochasticBracketing

/-- **Lower stochastic bracketing of the censored chain.** If $Q$ is row-stochastic on $\mathbb{N}$
and every exterior state hits $\mathcal{A}$ almost surely, then the first-column augmentation
$\underline{Q}^{\mathcal{A}}$ is dominated by the censored transition matrix $Q^{\mathcal{A}}$ in
the strong stochastic order: $\underline{Q}^{\mathcal{A}} \le_{\mathrm{st}} Q^{\mathcal{A}}$. -/
theorem firstColAugment_matrixStochLe_censoredMatrix {Q : ℕ → ℕ → ℝ}
    (hQ : Kernel.IsStochasticMatrix Q) {α : ℕ}
    (hAbs : ∀ a, Tendsto (fun m ↦ ∑' b, tabooExteriorPow Q α m a b) atTop (𝓝 0)) :
    MatrixStochLe (firstColAugment (principalSubmatrix Q α)) (censoredMatrix Q α) := by
  simp_rw [matrixStochLe_iff, vecStochLe_iff]
  intro i k
  by_cases hk0 : k = 0
  · subst hk0
    have h0 : ∀ l : Fin (α + 1), (0 : Fin (α + 1)) ≤ l := Fin.zero_le
    simp only [h0, ↓reduceIte,
      (isStochasticMatrix_firstColAugment_principalSubmatrix hQ α).row_sum i,
      (isStochasticMatrix_censoredMatrix hQ hAbs).row_sum i, le_rfl]
  · have hleft :
        (∑ l : Fin (α + 1),
          if k ≤ l then firstColAugment (principalSubmatrix Q α) i l else 0) =
          ∑ l : Fin (α + 1), if k ≤ l then Q i.val l.val else 0 := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hkl : k ≤ l
      · have hl0 : l ≠ 0 := fun hl ↦ hk0 (le_antisymm (hl ▸ hkl) (Fin.zero_le k))
        simp [hkl, hl0]
      · simp [hkl]
    rw [hleft]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    by_cases hkl : k ≤ l
    · simp only [hkl, ↓reduceIte, censoredMatrix_apply]
      exact le_add_of_nonneg_right (tsum_nonneg fun a ↦
        mul_nonneg (hQ.nonneg _ _) (exteriorFirstReturn_nonneg hQ.nonneg α a l))
    · simp [hkl]

/-- **Upper stochastic bracketing of the censored chain.** For any row-stochastic matrix $Q$ on
$\mathbb{N}$ and truncation threshold $\alpha \in \mathbb{N}$, the censored transition matrix
$Q^{\mathcal{A}}$ is dominated by the last-column augmentation $\overline{Q}^{\mathcal{A}}$ in
the strong stochastic order: $Q^{\mathcal{A}} \le_{\mathrm{st}} \overline{Q}^{\mathcal{A}}$. -/
theorem censoredMatrix_matrixStochLe_lastColAugment {Q : ℕ → ℕ → ℝ}
    (hQ : Kernel.IsStochasticMatrix Q) (α : ℕ) :
    MatrixStochLe (censoredMatrix Q α) (lastColAugment (principalSubmatrix Q α)) := by
  simp_rw [matrixStochLe_iff, vecStochLe_iff]
  intro i k
  have hright :
      (∑ l : Fin (α + 1),
        if k ≤ l then lastColAugment (principalSubmatrix Q α) i l else 0) =
        (∑ l : Fin (α + 1), if k ≤ l then Q i.val l.val else 0) +
          ∑' a : ℕ, Q i.val (α + 1 + a) := by
    rw [← rowDeficit_principalSubmatrix_eq_tsum hQ α i]
    have h1 :
        (∑ l : Fin (α + 1),
          if k ≤ l then lastColAugment (principalSubmatrix Q α) i l else 0) =
          (∑ l : Fin (α + 1), if k ≤ l then Q i.val l.val else 0) +
            ∑ l : Fin (α + 1),
              if l = Fin.last α then rowDeficit (principalSubmatrix Q α) i else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [lastColAugment_apply, principalSubmatrix_apply]
      by_cases hkl : k ≤ l <;> by_cases hll : l = Fin.last α
      · subst hll; simp [hkl]
      · simp [hkl, hll]
      · subst hll; exact absurd (Fin.le_last k) hkl
      · simp [hkl, hll]
    simpa using h1
  rw [hright]
  have hleft :
      (∑ l : Fin (α + 1), if k ≤ l then censoredMatrix Q α i l else 0) =
        (∑ l : Fin (α + 1), if k ≤ l then Q i.val l.val else 0) +
          ∑' a : ℕ, Q i.val (α + 1 + a) *
            ∑ l : Fin (α + 1), if k ≤ l then exteriorFirstReturn Q α a l else 0 := by
    have hsplit :
        (∑ l : Fin (α + 1), if k ≤ l then censoredMatrix Q α i l else 0) =
          (∑ l : Fin (α + 1), if k ≤ l then Q i.val l.val else 0) +
            ∑ l : Fin (α + 1),
              if k ≤ l then
                ∑' a : ℕ, Q i.val (α + 1 + a) * exteriorFirstReturn Q α a l
              else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [censoredMatrix_apply]
      split_ifs <;> simp
    rw [hsplit]
    congr 1
    have hite : ∀ l : Fin (α + 1),
        (if k ≤ l then
          ∑' a : ℕ, Q i.val (α + 1 + a) * exteriorFirstReturn Q α a l
        else 0) =
          ∑' a : ℕ, if k ≤ l then
            Q i.val (α + 1 + a) * exteriorFirstReturn Q α a l
          else 0 := by
      intro l
      split_ifs <;> simp
    simp_rw [hite]
    have hsum_l : ∀ l : Fin (α + 1),
        Summable (fun a : ℕ ↦
          if k ≤ l then Q i.val (α + 1 + a) * exteriorFirstReturn Q α a l else 0) := by
      intro l
      by_cases hkl : k ≤ l
      · simp only [hkl, ↓reduceIte]
        exact summable_mul_exteriorFirstReturn hQ α i l
      · simp [hkl]
    rw [← Summable.tsum_finsetSum fun l _ ↦ hsum_l l]
    refine tsum_congr fun a ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs <;> ring
  rw [hleft]
  have htail_le : ∀ a : ℕ,
      (∑ l : Fin (α + 1), if k ≤ l then exteriorFirstReturn Q α a l else 0) ≤ 1 := by
    intro a
    refine (Finset.sum_le_sum fun l _ ↦ ?_).trans (sum_exteriorFirstReturn_le_one hQ α a)
    split_ifs
    · exact le_rfl
    · exact exteriorFirstReturn_nonneg hQ.nonneg α a l
  have htail_nn : ∀ a : ℕ,
      0 ≤ ∑ l : Fin (α + 1), if k ≤ l then exteriorFirstReturn Q α a l else 0 := by
    intro a
    refine Finset.sum_nonneg fun l _ ↦ ?_
    split_ifs
    · exact exteriorFirstReturn_nonneg hQ.nonneg α a l
    · exact le_rfl
  refine add_le_add_right (Summable.tsum_le_tsum
    (fun a ↦ mul_le_of_le_one_right (hQ.nonneg _ _) (htail_le a))
    (Summable.of_nonneg_of_le (fun a ↦ mul_nonneg (hQ.nonneg _ _) (htail_nn a))
      (fun a ↦ mul_le_of_le_one_right (hQ.nonneg _ _) (htail_le a))
      (summable_nat_add_shifted_aug α (hQ.summable i.val)))
    (summable_nat_add_shifted_aug α (hQ.summable i.val))) _

end StochasticBracketing

/-! ### 3. Tail-Monotonicity Criterion and Stationary Bounds -/

section TailMonotoneCriterion

/-- For every $i, k \in \mathrm{Fin}(\alpha + 1)$, the upper-tail sum of the last-column
augmentation $\overline{Q}^{\mathcal{A}}$ equals $1$ minus the strict lower prefix sum of $Q$:
$$\sum_{l = k}^{\alpha} \overline{Q}^{\mathcal{A}}_{i, l} =
  1 - \sum_{l < k} Q(i.\mathrm{val}, l.\mathrm{val}).$$ -/
theorem tailSum_lastColAugment_eq_one_sub {Q : ℕ → ℕ → ℝ}
    (hQ : Kernel.IsStochasticMatrix Q) (α : ℕ) (i k : Fin (α + 1)) :
    (∑ l : Fin (α + 1), if k ≤ l then lastColAugment (principalSubmatrix Q α) i l else 0) =
      1 - ∑ l : Fin (α + 1), if l < k then Q i.val l.val else 0 := by
  have hrow := (isStochasticMatrix_lastColAugment_principalSubmatrix hQ α).row_sum i
  have hpart :
      (∑ l : Fin (α + 1), if l < k then lastColAugment (principalSubmatrix Q α) i l else 0) +
        (∑ l : Fin (α + 1),
          if k ≤ l then lastColAugment (principalSubmatrix Q α) i l else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← hrow]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rcases lt_or_ge l k with hlt | hge
    · simp [hlt, not_le_of_gt hlt]
    · simp [hge, not_lt_of_ge hge]
  have hlt_eq :
      (∑ l : Fin (α + 1), if l < k then lastColAugment (principalSubmatrix Q α) i l else 0) =
        ∑ l : Fin (α + 1), if l < k then Q i.val l.val else 0 := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hlk : l < k
    · have hne : l ≠ Fin.last α := ne_of_lt (lt_of_lt_of_le hlk (Fin.le_last k))
      simp [hlk, hne]
    · simp [hlk]
  linarith

/-- For every $i, k \in \mathrm{Fin}(\alpha + 1)$, the upper-tail sum of the last-column
augmentation $\overline{Q}^{\mathcal{A}}$ equals the exact infinite tail sum of row $i$ of $Q$:
$$\sum_{l = k}^{\alpha} \overline{Q}^{\mathcal{A}}_{i, l} =
  \sum_{n = 0}^{\infty} Q(i.\mathrm{val}, k.\mathrm{val} + n).$$ -/
theorem tailSum_lastColAugment_eq_tsum {Q : ℕ → ℕ → ℝ}
    (hQ : Kernel.IsStochasticMatrix Q) (α : ℕ) (i k : Fin (α + 1)) :
    (∑ l : Fin (α + 1), if k ≤ l then lastColAugment (principalSubmatrix Q α) i l else 0) =
      ∑' n : ℕ, Q i.val (k.val + n) := by
  rw [tailSum_lastColAugment_eq_one_sub hQ α i k]
  have hpref :
      (∑ l : Fin (α + 1), if l < k then Q i.val l.val else 0) =
        ∑ m ∈ Finset.range k.val, Q i.val m := by
    have hlt :
        (∑ l : Fin (α + 1), if l < k then Q i.val l.val else 0) =
          ∑ l : Fin (α + 1), if l.val < k.val then Q i.val l.val else 0 :=
      rfl
    rw [hlt, Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ if m < k.val then Q i.val m else 0) (α + 1)]
    have hcongr :
        (∑ m ∈ Finset.range (α + 1), if m < k.val then Q i.val m else 0) =
          ∑ m ∈ Finset.range (α + 1), if m ∈ Finset.range k.val then Q i.val m else 0 := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [Finset.mem_range]
    rw [hcongr, ← Finset.sum_filter]
    congr 1
    ext m
    simp only [Finset.mem_filter, Finset.mem_range]
    have := Nat.le_of_lt k.isLt
    omega
  rw [hpref]
  have hsplit := (hQ.summable i.val).sum_add_tsum_nat_add k.val
  rw [hQ.tsum_eq_one i.val] at hsplit
  have hcomm : (∑' n : ℕ, Q i.val (n + k.val)) = ∑' n : ℕ, Q i.val (k.val + n) :=
    tsum_congr fun n ↦ by rw [Nat.add_comm n k.val]
  linarith

/-- **Infinite tail-monotonicity criterion for the last-column augmentation.** For a row-stochastic
matrix $Q$ on $\mathbb{N}$ and $\alpha \in \mathbb{N}$, $\overline{Q}^{\mathcal{A}}$ is
stochastically monotone if and only if
$$\sum_{n = 0}^{\infty} Q(i.\mathrm{val}, k.\mathrm{val} + n) \le
  \sum_{n = 0}^{\infty} Q(j.\mathrm{val}, k.\mathrm{val} + n)$$
for all $i \le j$ in $\mathrm{Fin}(\alpha + 1)$ and all $k \in \mathrm{Fin}(\alpha + 1)$. -/
theorem isStochMonotone_lastColAugment_iff {Q : ℕ → ℕ → ℝ}
    (hQ : Kernel.IsStochasticMatrix Q) (α : ℕ) :
    IsStochMonotone (lastColAugment (principalSubmatrix Q α)) ↔
      ∀ ⦃i j : Fin (α + 1)⦄, i ≤ j → ∀ k : Fin (α + 1),
        (∑' n : ℕ, Q i.val (k.val + n)) ≤ ∑' n : ℕ, Q j.val (k.val + n) := by
  simp only [isStochMonotone_iff, vecStochLe_iff, tailSum_lastColAugment_eq_tsum hQ α]

/-- **Stationary stochastic dominance under Cesàro convergence.** If $Q$ is row-stochastic on
$\mathbb{N}$ with almost-sure exterior absorption into $\mathcal{A}$ and stochastically monotone
last-column augmentation $\overline{Q}^{\mathcal{A}}$, and if the Cesàro averages of
$(u^{\mathsf{T}} (Q^{\mathcal{A}})^n)$ and $(v^{\mathsf{T}} (\overline{Q}^{\mathcal{A}})^n)$
converge to $\pi^{(\alpha)}$ and $\pi_u$, respectively, for probability distributions
$u \le_{\mathrm{st}} v$, then $\pi^{(\alpha)} \le_{\mathrm{st}} \pi_u$. -/
theorem censoredStationaryDist_vecStochLe_of_tendsto_cesaro {Q : ℕ → ℕ → ℝ}
    (hQ : Kernel.IsStochasticMatrix Q) {α : ℕ}
    (hAbs : ∀ a, Tendsto (fun m ↦ ∑' b, tabooExteriorPow Q α m a b) atTop (𝓝 0))
    (hMono : IsStochMonotone (lastColAugment (principalSubmatrix Q α)))
    {u v : Fin (α + 1) → ℝ} (hu : IsProbDist u) (hv : IsProbDist v)
    (huv : VecStochLe u v) {π : ℕ → ℝ} {π_u : Fin (α + 1) → ℝ}
    (huLim : Tendsto (fun n : ℕ ↦
      (1 / (n : ℝ)) • ∑ t ∈ Finset.range n, u ᵥ* ((censoredMatrix Q α) ^ t))
      atTop (𝓝 (censoredStationaryDist π α)))
    (hvLim : Tendsto (fun n : ℕ ↦
      (1 / (n : ℝ)) • ∑ t ∈ Finset.range n,
        v ᵥ* ((lastColAugment (principalSubmatrix Q α)) ^ t))
      atTop (𝓝 π_u)) :
    VecStochLe (censoredStationaryDist π α) π_u :=
  vecStochLe_of_tendsto_cesaro (isStochasticMatrix_censoredMatrix hQ hAbs)
    (isStochasticMatrix_lastColAugment_principalSubmatrix hQ α)
    (censoredMatrix_matrixStochLe_lastColAugment hQ α) (Or.inr hMono)
    hu hv huv huLim hvLim

/-- **Unconditional stationary stochastic dominance for unichain truncations.** If $Q$ is
row-stochastic on $\mathbb{N}$ with stationary probability distribution $\pi$ satisfying
$\sum_{i : \mathrm{Fin}(\alpha + 1)} \pi(i.\mathrm{val}) > 0$ and almost-sure exterior
absorption, and if $\overline{Q}^{\mathcal{A}}$ is stochastically monotone with both
$Q^{\mathcal{A}}$ and $\overline{Q}^{\mathcal{A}}$ unichain, then
$\pi^{(\alpha)} \le_{\mathrm{st}} \pi_u$ where $\pi_u$ is the unique stationary distribution of
$\overline{Q}^{\mathcal{A}}$. -/
theorem censoredStationaryDist_vecStochLe_of_isUnichain {Q : ℕ → ℕ → ℝ}
    (hQ : Kernel.IsStochasticMatrix Q) {α : ℕ}
    (hAbs : ∀ a, Tendsto (fun m ↦ ∑' b, tabooExteriorPow Q α m a b) atTop (𝓝 0))
    (hMono : IsStochMonotone (lastColAugment (principalSubmatrix Q α)))
    (hCens : (censoredMatrix Q α).IsUnichain)
    (hLast : (lastColAugment (principalSubmatrix Q α)).IsUnichain)
    {π : ℕ → ℝ} (hπ_nonneg : ∀ k, 0 ≤ π k) (hπ_sum : Summable π)
    (hS : 0 < ∑ i : Fin (α + 1), π i.val) (hπ_stat : ∀ j, ∑' i, π i * Q i j = π j) :
    VecStochLe (censoredStationaryDist π α) hLast.stationary := by
  have hEq : censoredStationaryDist π α = hCens.stationary :=
    hCens.eq_stationary (isProbDist_censoredStationaryDist hπ_nonneg hS)
      (isStationaryMeasure_censoredStationaryDist hQ hAbs hπ_nonneg hπ_sum hπ_stat)
  rw [hEq]
  exact stationary_vecStochLe_of_isUnichain hCens hLast
    (censoredMatrix_matrixStochLe_lastColAugment hQ α) (Or.inr hMono)

/-- For an irreducible row-stochastic matrix $Q$ on $\mathbb{N}$ admitting a stationary
probability distribution $\pi$, if $\overline{Q}^{\mathcal{A}}$ is stochastically monotone and
both $Q^{\mathcal{A}}$ and $\overline{Q}^{\mathcal{A}}$ are unichain, then
$\pi^{(\alpha)} \le_{\mathrm{st}} \pi_u$ unconditionally. -/
theorem censoredStationaryDist_vecStochLe_of_isIrreducible {Q : ℕ → ℕ → ℝ}
    (hQ : Kernel.IsStochasticMatrix Q)
    (hIrr : Kernel.IsIrreducible Measure.count (Kernel.transitionKernelOfMatrix Q))
    {π : ℕ → ℝ} (hπ_nonneg : ∀ k, 0 ≤ π k) (hπ_sum : Summable π)
    (hπ_one : ∑' k, π k = 1) (hπ_stat : ∀ j, ∑' i, π i * Q i j = π j) (α : ℕ)
    (hMono : IsStochMonotone (lastColAugment (principalSubmatrix Q α)))
    (hCens : (censoredMatrix Q α).IsUnichain)
    (hLast : (lastColAugment (principalSubmatrix Q α)).IsUnichain) :
    VecStochLe (censoredStationaryDist π α) hLast.stationary := by
  obtain ⟨hS, hAbs⟩ := exists_pos_sum_and_tendsto_tabooExteriorPow_of_isIrreducible
    hQ hIrr hπ_nonneg hπ_sum hπ_one hπ_stat α
  exact censoredStationaryDist_vecStochLe_of_isUnichain hQ hAbs hMono hCens hLast
    hπ_nonneg hπ_sum hS hπ_stat

end TailMonotoneCriterion

/-! ### 4. First-Column Augmentation Counterexample and Positive Witness -/

section CounterexampleAndWitnesses

/-- Deterministic-arrival single-server queue transition matrix with state-dependent threshold
service $s : \mathbb{N} \to \mathbb{N}$: from state $i$, the chain transitions deterministically to
$\max(i - s(i), 0) + 1$. -/
def thresholdUnitQueue (s : ℕ → ℕ) : ℕ → ℕ → ℝ :=
  fun i j ↦ if j = max (i - s i) 0 + 1 then 1 else 0

/-- Definitional equality for `PaperLib.ProbabilityTheory.thresholdUnitQueue`. -/
lemma thresholdUnitQueue_def (s : ℕ → ℕ) :
    thresholdUnitQueue s = fun i j ↦ if j = max (i - s i) 0 + 1 then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `PaperLib.ProbabilityTheory.thresholdUnitQueue`. -/
@[simp, grind =]
lemma thresholdUnitQueue_apply (s : ℕ → ℕ) (i j : ℕ) :
    thresholdUnitQueue s i j = if j = max (i - s i) 0 + 1 then 1 else 0 := by
  rfl

/-- For any threshold service schedule $s : \mathbb{N} \to \mathbb{N}$,
`PaperLib.ProbabilityTheory.thresholdUnitQueue s` is a row-stochastic matrix on $\mathbb{N}$. -/
theorem isStochasticMatrix_thresholdUnitQueue (s : ℕ → ℕ) :
    Kernel.IsStochasticMatrix (thresholdUnitQueue s) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [thresholdUnitQueue_apply]
    split_ifs <;> positivity
  · have hsum : Summable (thresholdUnitQueue s i) :=
      summable_of_ne_finset_zero (s := {max (i - s i) 0 + 1}) fun j hj ↦ by
        rw [thresholdUnitQueue_apply, ite_eq_right (fun h ↦ hj (by simp [h]))]
    refine ⟨hsum, ?_⟩
    rw [tsum_eq_single (max (i - s i) 0 + 1) fun j hj ↦ by
      rw [thresholdUnitQueue_apply, ite_eq_right hj]]
    simp

/-- Closed-form evaluation of the upper tail sum of
`PaperLib.ProbabilityTheory.thresholdUnitQueue s`:
$$\sum_{n = 0}^{\infty} Q(i, k + n) = \begin{cases}
  1 & \text{if } k \le \max(i - s(i), 0) + 1, \\
  0 & \text{otherwise.}
\end{cases}$$ -/
lemma tsum_thresholdUnitQueue_eq (s : ℕ → ℕ) (i k : ℕ) :
    (∑' n : ℕ, thresholdUnitQueue s i (k + n)) =
      if k ≤ max (i - s i) 0 + 1 then 1 else 0 := by
  split_ifs with hkm
  · have hterm : (fun n : ℕ ↦ thresholdUnitQueue s i (k + n)) =
        fun n : ℕ ↦ if n = max (i - s i) 0 + 1 - k then 1 else 0 := by
      ext n
      rw [thresholdUnitQueue_apply]
      split_ifs with hn1 hn2 hn2
      · rfl
      · exact absurd (by omega) hn2
      · exact absurd (by omega) hn1
      · rfl
    rw [hterm, tsum_ite_eq]
  · have hzero : ∀ n : ℕ, thresholdUnitQueue s i (k + n) = 0 := by
      intro n
      rw [thresholdUnitQueue_apply]
      exact ite_eq_right (by omega)
    simp_rw [hzero, tsum_zero]

/-- Whenever the threshold service increments satisfy $s(i + 1) \le s(i) + 1$ for all
$i \in \mathbb{N}$, the infinite upper-tail sums of
`PaperLib.ProbabilityTheory.thresholdUnitQueue s` are nondecreasing in the starting state
$i \in \mathbb{N}$. -/
theorem tsum_thresholdUnitQueue_mono {s : ℕ → ℕ} (hs : ∀ i, s (i + 1) ≤ s i + 1)
    {i j : ℕ} (hij : i ≤ j) (k : ℕ) :
    (∑' n : ℕ, thresholdUnitQueue s i (k + n)) ≤
      ∑' n : ℕ, thresholdUnitQueue s j (k + n) := by
  rw [tsum_thresholdUnitQueue_eq, tsum_thresholdUnitQueue_eq]
  have hmono : Monotone fun u : ℕ ↦ max (u - s u) 0 + 1 := by
    refine monotone_nat_of_le_succ fun u ↦ ?_
    have hu := hs u
    omega
  have hle : max (i - s i) 0 + 1 ≤ max (j - s j) 0 + 1 := hmono hij
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans hle) h2
  · exact zero_le_one
  · exact le_rfl

/-- Whenever the threshold service increments satisfy $s(i + 1) \le s(i) + 1$ for all
$i \in \mathbb{N}$, `PaperLib.ProbabilityTheory.thresholdUnitQueue s` satisfies the infinite
tail-monotonicity criterion on $\mathrm{Fin}(\alpha + 1)$ for every $\alpha \in \mathbb{N}$. -/
theorem tsum_thresholdUnitQueue_le_of_le {s : ℕ → ℕ}
    (hs : ∀ i, s (i + 1) ≤ s i + 1) (α : ℕ)
    ⦃i j : Fin (α + 1)⦄ (hij : i ≤ j) (k : Fin (α + 1)) :
    (∑' n : ℕ, thresholdUnitQueue s i.val (k.val + n)) ≤
      ∑' n : ℕ, thresholdUnitQueue s j.val (k.val + n) :=
  tsum_thresholdUnitQueue_mono hs hij k.val

/-- Whenever $s(i + 1) \le s(i) + 1$ for all $i \in \mathbb{N}$, the last-column augmentation
$\overline{Q}^{\mathcal{A}}$ of `PaperLib.ProbabilityTheory.thresholdUnitQueue s` is
stochastically monotone for every $\alpha \in \mathbb{N}$. -/
theorem isStochMonotone_lastColAugment_thresholdUnitQueue {s : ℕ → ℕ}
    (hs : ∀ i, s (i + 1) ≤ s i + 1) (α : ℕ) :
    IsStochMonotone (lastColAugment (principalSubmatrix (thresholdUnitQueue s) α)) :=
  (isStochMonotone_lastColAugment_iff (isStochasticMatrix_thresholdUnitQueue s) α).mpr
    (tsum_thresholdUnitQueue_le_of_le hs α)

/-- **First-column augmentation non-monotonicity counterexample:** for $\alpha = 1$ and the zero
threshold service schedule $s(i) = 0$, the first-column augmentation
$\underline{Q}^{\mathcal{A}}$ of `PaperLib.ProbabilityTheory.thresholdUnitQueue (fun _ ↦ 0)`
fails to be stochastically monotone, even though $Q$ satisfies the infinite tail-monotonicity
criterion for every $\alpha \in \mathbb{N}$. -/
theorem not_isStochMonotone_firstColAugment_thresholdUnitQueue :
    ¬ IsStochMonotone
      (firstColAugment (principalSubmatrix (thresholdUnitQueue (fun _ ↦ 0)) 1)) := by
  intro hMono
  have h1 := (hMono.vecStochLe (by decide : (0 : Fin 2) ≤ 1)).le 1
  simp [Fin.sum_univ_two, thresholdUnitQueue_apply] at h1
  norm_num at h1

/-- Combined witness for `PaperLib.ProbabilityTheory.thresholdUnitQueue (fun _ ↦ 0)`: a
row-stochastic matrix on $\mathbb{N}$ whose last-column augmentation $\overline{Q}^{\mathcal{A}}$
is stochastically monotone for every $\alpha \in \mathbb{N}$, while its first-column augmentation
$\underline{Q}^{\mathcal{A}}$ at $\alpha = 1$ fails to be stochastically monotone. -/
theorem exists_tailMono_not_isStochMonotone_firstColAugment :
    ∃ Q : ℕ → ℕ → ℝ,
      Kernel.IsStochasticMatrix Q ∧
        (∀ α : ℕ, IsStochMonotone (lastColAugment (principalSubmatrix Q α))) ∧
        ¬ IsStochMonotone (firstColAugment (principalSubmatrix Q 1)) :=
  ⟨thresholdUnitQueue (fun _ ↦ 0),
    isStochasticMatrix_thresholdUnitQueue (fun _ ↦ 0),
    isStochMonotone_lastColAugment_thresholdUnitQueue (fun _ ↦ by omega),
    not_isStochMonotone_firstColAugment_thresholdUnitQueue⟩

/-- Positive infinite-state witness on `PaperLib.ProbabilityTheory.geomResetMatrix`: for every
$\alpha \in \mathbb{N}$, the last-column augmentation $\overline{Q}^{\mathcal{A}}$ is
stochastically monotone and unichain, $Q^{\mathcal{A}}$ is unichain, and the censored stationary
distribution is dominated by the stationary distribution of $\overline{Q}^{\mathcal{A}}$. -/
theorem censoredStationaryDist_vecStochLe_geomResetMatrix (α : ℕ) :
    ∃ hLast : (lastColAugment (principalSubmatrix geomResetMatrix α)).IsUnichain,
      (censoredMatrix geomResetMatrix α).IsUnichain ∧
        IsStochMonotone (lastColAugment (principalSubmatrix geomResetMatrix α)) ∧
        VecStochLe (censoredStationaryDist geomResetDist α) hLast.stationary := by
  have hMono : IsStochMonotone (lastColAugment (principalSubmatrix geomResetMatrix α)) :=
    (isStochMonotone_lastColAugment_iff isStochasticMatrix_geomResetMatrix α).mpr
      fun _ _ _ _ ↦ le_rfl
  have hCensStoch : IsStochasticMatrix (censoredMatrix geomResetMatrix α) :=
    (isStationaryMeasure_censoredMatrix_geomResetMatrix α).1
  have hCens : (censoredMatrix geomResetMatrix α).IsUnichain := by
    rw [Matrix.isUnichain_iff_exists_forall_pow_pos hCensStoch]
    refine ⟨0, fun x ↦ ⟨1, ?_⟩⟩
    rw [pow_one, censoredMatrix_apply, Fin.val_zero]
    have hpos : 0 < geomResetMatrix x.val 0 := by
      change 0 < (1 / 2 : ℝ) ^ (0 + 1)
      positivity
    have hnn : 0 ≤ ∑' a : ℕ,
        geomResetMatrix x.val (α + 1 + a) * exteriorFirstReturn geomResetMatrix α a 0 :=
      tsum_nonneg fun a ↦ mul_nonneg (isStochasticMatrix_geomResetMatrix.nonneg _ _)
        (exteriorFirstReturn_nonneg isStochasticMatrix_geomResetMatrix.nonneg α a 0)
    linarith
  have hLastStoch : IsStochasticMatrix (lastColAugment (principalSubmatrix geomResetMatrix α)) :=
    isStochasticMatrix_lastColAugment_principalSubmatrix isStochasticMatrix_geomResetMatrix α
  have hLast : (lastColAugment (principalSubmatrix geomResetMatrix α)).IsUnichain := by
    rw [Matrix.isUnichain_iff_exists_forall_pow_pos hLastStoch]
    refine ⟨0, fun x ↦ ⟨1, ?_⟩⟩
    rw [pow_one, lastColAugment_apply, principalSubmatrix_apply, Fin.val_zero]
    have hpos : 0 < geomResetMatrix x.val 0 := by
      change 0 < (1 / 2 : ℝ) ^ (0 + 1)
      positivity
    have hdef : 0 ≤ rowDeficit (principalSubmatrix geomResetMatrix α) x :=
      rowDeficit_nonneg (sum_principalSubmatrix_le_one isStochasticMatrix_geomResetMatrix α) x
    split_ifs <;> linarith
  have hnonneg : ∀ k, 0 ≤ geomResetDist k := fun k ↦ by
    change 0 ≤ (1 / 2 : ℝ) ^ (k + 1)
    positivity
  exact ⟨hLast, hCens, hMono, censoredStationaryDist_vecStochLe_of_isIrreducible
    isStochasticMatrix_geomResetMatrix isIrreducible_geomResetMatrix
    hnonneg summable_geomResetDist tsum_geomResetDist isStationary_geomResetDist α
    hMono hCens hLast⟩

end CounterexampleAndWitnesses

end PaperLib.ProbabilityTheory
