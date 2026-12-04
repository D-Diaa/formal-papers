/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Metric Fluctuations and Separated-Index Fluctuation Bounds

Foundational theory of $\varepsilon$-fluctuations and $\beta$-separated $\varepsilon$-fluctuations
for sequences in pseudometric and normed vector spaces, together with a four-way equivalence
characterizing Cauchy sequences via finite fluctuation bounds at arbitrary or separated index
scales, and concrete positive, negative, and separation examples on $\mathbb{R}$ and
$\ell^2(\mathbb{N})$. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Metric.HasAtMostFluctuations`: a sequence `x : ℕ → α` has at most `N`
  `ε`-fluctuations if every strictly increasing tuple `n₀ < n₁ < ... < nₖ` with
  `ε ≤ dist (x nᵢ) (x nᵢ₊₁)` satisfies `k ≤ N`.
- `PaperLib.Metric.HasAtMostFluctuationsAtDist`: `β`-separated fluctuation bound requiring
  additionally `β nᵢ ≤ nᵢ₊₁` for each `0 ≤ i < k`.

## Main results

- `PaperLib.Metric.HasAtMostFluctuations.mono_bound`,
  `PaperLib.Metric.HasAtMostFluctuations.mono_eps`,
  `PaperLib.Metric.HasAtMostFluctuationsAtDist.mono_bound`,
  `PaperLib.Metric.HasAtMostFluctuationsAtDist.mono_eps`,
  `PaperLib.Metric.HasAtMostFluctuationsAtDist.mono_dist`,
  `PaperLib.Metric.HasAtMostFluctuations.hasAtMostFluctuationsAtDist`,
  `PaperLib.Metric.hasAtMostFluctuationsAtDist_succ_iff`,
  `PaperLib.Metric.hasAtMostFluctuationsAtDist_id_iff`,
  `PaperLib.Metric.hasAtMostFluctuations_const`,
  `PaperLib.Metric.hasAtMostFluctuationsAtDist_const`,
  `PaperLib.Metric.HasAtMostFluctuations.of_cauchy_bound`,
  `PaperLib.Metric.HasAtMostFluctuationsAtDist.of_cauchy_bound`: monotonicity, specialization,
  constant-sequence, and Cauchy-tail bounds.
- `PaperLib.Metric.cauchySeq_of_forall_exists_hasAtMostFluctuationsAtDist`,
  `PaperLib.Metric.cauchySeq_iff_forall_exists_hasAtMostFluctuations`,
  `PaperLib.Metric.cauchySeq_tfae_fluctuations`: Cauchy characterizations and four-way equivalence.
- `PaperLib.Metric.hasAtMostFluctuations_smul_iff`,
  `PaperLib.Metric.hasAtMostFluctuationsAtDist_smul_iff`,
  `PaperLib.Metric.hasAtMostFluctuations_inv_smul_iff`,
  `PaperLib.Metric.hasAtMostFluctuationsAtDist_inv_smul_iff`: normed-space positive scaling
  equivalences.
- `PaperLib.Metric.hasAtMostFluctuations_const_zero_real`,
  `PaperLib.Metric.not_hasAtMostFluctuations_alternating_real`,
  `PaperLib.Metric.exists_lp_two_zero_fluctuationsAtDist_two_and_unbounded`: concrete positive,
  negative, and separation results on `ℝ` and `ℓ²(ℕ)`.

## References

- U. Kohlenbach, *Applied Proof Theory: Proof Interpretations and Their Use in Mathematics*,
  Springer Monographs in Mathematics, Springer, 2008 (`doi:10.1007/978-3-540-77533-1`).
- J. Avigad, P. Gerhardy, and H. Towsner, *Local stability of ergodic averages*, Trans. Amer.
  Math. Soc. 362 (2010), 261–288 (`doi:10.1090/s0002-9947-09-04814-4`).

## Tags

metric space, Cauchy sequence, fluctuations, metastability, quantitative convergence
-/

public section

open scoped ENNReal

namespace PaperLib.Metric

/-! ### 1. Core Fluctuation Predicates and Monotonicity -/

section PseudoMetricSpace

variable {α : Type*} [PseudoMetricSpace α]

/-- A sequence `x : ℕ → α` in a pseudometric space has at most `N` `ε`-fluctuations if for every
`k : ℕ` and every strictly increasing sequence of indices `n : Fin (k + 1) → ℕ` satisfying
`ε ≤ dist (x (n i.castSucc)) (x (n i.succ))` for all `i : Fin k`, one has `k ≤ N`. -/
@[expose]
def HasAtMostFluctuations (x : ℕ → α) (ε : ℝ) (N : ℕ) : Prop :=
  ∀ (k : ℕ) (n : Fin (k + 1) → ℕ), StrictMono n →
    (∀ i : Fin k, ε ≤ dist (x (n i.castSucc)) (x (n i.succ))) → k ≤ N

/-- Definitional equality for `HasAtMostFluctuations`. -/
lemma hasAtMostFluctuations_def (x : ℕ → α) (ε : ℝ) (N : ℕ) :
    HasAtMostFluctuations x ε N =
      ∀ (k : ℕ) (n : Fin (k + 1) → ℕ), StrictMono n →
        (∀ i : Fin k, ε ≤ dist (x (n i.castSucc)) (x (n i.succ))) → k ≤ N := rfl

/-- Characterization of `HasAtMostFluctuations` in terms of `ε`-jumps on strictly increasing
tuples. -/
lemma hasAtMostFluctuations_iff {x : ℕ → α} {ε : ℝ} {N : ℕ} :
    HasAtMostFluctuations x ε N ↔
      ∀ (k : ℕ) (n : Fin (k + 1) → ℕ), StrictMono n →
        (∀ i : Fin k, ε ≤ dist (x (n i.castSucc)) (x (n i.succ))) → k ≤ N := Iff.rfl

/-- A sequence `x : ℕ → α` in a pseudometric space has at most `N` `ε`-fluctuations at index
separation `β : ℕ → ℕ` if for every `k : ℕ` and every strictly increasing sequence of indices
`n : Fin (k + 1) → ℕ` satisfying `β (n i.castSucc) ≤ n i.succ` and
`ε ≤ dist (x (n i.castSucc)) (x (n i.succ))` for all `i : Fin k`, one has `k ≤ N`. -/
@[expose]
def HasAtMostFluctuationsAtDist (x : ℕ → α) (ε : ℝ) (β : ℕ → ℕ) (N : ℕ) : Prop :=
  ∀ (k : ℕ) (n : Fin (k + 1) → ℕ), StrictMono n →
    (∀ i : Fin k, β (n i.castSucc) ≤ n i.succ) →
    (∀ i : Fin k, ε ≤ dist (x (n i.castSucc)) (x (n i.succ))) → k ≤ N

/-- Definitional equality for `HasAtMostFluctuationsAtDist`. -/
lemma hasAtMostFluctuationsAtDist_def (x : ℕ → α) (ε : ℝ) (β : ℕ → ℕ) (N : ℕ) :
    HasAtMostFluctuationsAtDist x ε β N =
      ∀ (k : ℕ) (n : Fin (k + 1) → ℕ), StrictMono n →
        (∀ i : Fin k, β (n i.castSucc) ≤ n i.succ) →
        (∀ i : Fin k, ε ≤ dist (x (n i.castSucc)) (x (n i.succ))) → k ≤ N := rfl

/-- Characterization of `HasAtMostFluctuationsAtDist` in terms of `β`-separated `ε`-jumps on
strictly increasing tuples. -/
lemma hasAtMostFluctuationsAtDist_iff {x : ℕ → α} {ε : ℝ} {β : ℕ → ℕ} {N : ℕ} :
    HasAtMostFluctuationsAtDist x ε β N ↔
      ∀ (k : ℕ) (n : Fin (k + 1) → ℕ), StrictMono n →
        (∀ i : Fin k, β (n i.castSucc) ≤ n i.succ) →
        (∀ i : Fin k, ε ≤ dist (x (n i.castSucc)) (x (n i.succ))) → k ≤ N := Iff.rfl

/-- Increasing the fluctuation count upper bound preserves `HasAtMostFluctuations`. -/
theorem HasAtMostFluctuations.mono_bound {x : ℕ → α} {ε : ℝ} {N M : ℕ}
    (h : HasAtMostFluctuations x ε N) (hNM : N ≤ M) :
    HasAtMostFluctuations x ε M :=
  fun k n hn hdist ↦ (h k n hn hdist).trans hNM

/-- Increasing the jump threshold preserves `HasAtMostFluctuations`. -/
theorem HasAtMostFluctuations.mono_eps {x : ℕ → α} {ε₁ ε₂ : ℝ} {N : ℕ}
    (h : HasAtMostFluctuations x ε₁ N) (hε : ε₁ ≤ ε₂) :
    HasAtMostFluctuations x ε₂ N :=
  fun k n hn hdist ↦ h k n hn fun i ↦ hε.trans (hdist i)

/-- Increasing the fluctuation count upper bound preserves `HasAtMostFluctuationsAtDist`. -/
theorem HasAtMostFluctuationsAtDist.mono_bound {x : ℕ → α} {ε : ℝ} {β : ℕ → ℕ} {N M : ℕ}
    (h : HasAtMostFluctuationsAtDist x ε β N) (hNM : N ≤ M) :
    HasAtMostFluctuationsAtDist x ε β M :=
  fun k n hn hβ hdist ↦ (h k n hn hβ hdist).trans hNM

/-- Increasing the jump threshold preserves `HasAtMostFluctuationsAtDist`. -/
theorem HasAtMostFluctuationsAtDist.mono_eps {x : ℕ → α} {ε₁ ε₂ : ℝ} {β : ℕ → ℕ} {N : ℕ}
    (h : HasAtMostFluctuationsAtDist x ε₁ β N) (hε : ε₁ ≤ ε₂) :
    HasAtMostFluctuationsAtDist x ε₂ β N :=
  fun k n hn hβ hdist ↦ h k n hn hβ fun i ↦ hε.trans (hdist i)

/-- Pointwise increasing the index-separation function preserves `HasAtMostFluctuationsAtDist`. -/
theorem HasAtMostFluctuationsAtDist.mono_dist {x : ℕ → α} {ε : ℝ} {β₁ β₂ : ℕ → ℕ} {N : ℕ}
    (h : HasAtMostFluctuationsAtDist x ε β₁ N) (hβ : ∀ m, β₁ m ≤ β₂ m) :
    HasAtMostFluctuationsAtDist x ε β₂ N :=
  fun k n hn hsep hdist ↦ h k n hn (fun i ↦ (hβ _).trans (hsep i)) hdist

/-- Any global fluctuation bound implies the same bound at arbitrary index separation `β`. -/
theorem HasAtMostFluctuations.hasAtMostFluctuationsAtDist {x : ℕ → α} {ε : ℝ} {N : ℕ}
    (h : HasAtMostFluctuations x ε N) (β : ℕ → ℕ) :
    HasAtMostFluctuationsAtDist x ε β N :=
  fun k n hn _ hdist ↦ h k n hn hdist

/-- Separation by `β m = m + 1` is equivalent to unconstrained strict monotonicity. -/
theorem hasAtMostFluctuationsAtDist_succ_iff {x : ℕ → α} {ε : ℝ} {N : ℕ} :
    HasAtMostFluctuationsAtDist x ε (· + 1) N ↔ HasAtMostFluctuations x ε N := by
  refine ⟨fun h k n hn hdist ↦ h k n hn (fun i ↦ ?_) hdist,
    fun h ↦ h.hasAtMostFluctuationsAtDist (· + 1)⟩
  exact Nat.succ_le_of_lt (hn Fin.castSucc_lt_succ)

/-- Separation by the identity function `id` is equivalent to unconstrained fluctuations. -/
theorem hasAtMostFluctuationsAtDist_id_iff {x : ℕ → α} {ε : ℝ} {N : ℕ} :
    HasAtMostFluctuationsAtDist x ε id N ↔ HasAtMostFluctuations x ε N := by
  refine ⟨fun h k n hn hdist ↦ h k n hn (fun i ↦ ?_) hdist,
    fun h ↦ h.hasAtMostFluctuationsAtDist id⟩
  exact (hn Fin.castSucc_lt_succ).le

/-- A constant sequence has `0` `ε`-fluctuations for every `ε > 0`. -/
theorem hasAtMostFluctuations_const (a : α) {ε : ℝ} (hε : 0 < ε) :
    HasAtMostFluctuations (fun _ ↦ a) ε 0 := by
  intro k n _ hdist
  by_cases hk : 0 < k
  · have h0 := hdist ⟨0, hk⟩
    rw [dist_self] at h0
    linarith
  · omega

/-- A constant sequence has `0` `β`-separated `ε`-fluctuations for every `ε > 0`. -/
theorem hasAtMostFluctuationsAtDist_const (a : α) {ε : ℝ} (hε : 0 < ε) (β : ℕ → ℕ) :
    HasAtMostFluctuationsAtDist (fun _ ↦ a) ε β 0 :=
  (hasAtMostFluctuations_const a hε).hasAtMostFluctuationsAtDist β

private lemma strictMono_fin_ge_val {m : ℕ} {n : Fin m → ℕ} (hn : StrictMono n) :
    ∀ j : Fin m, j.val ≤ n j := by
  intro ⟨j, hj⟩
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have hlt : n ⟨j, Nat.lt_of_succ_lt hj⟩ < n ⟨j + 1, hj⟩ := hn (Nat.lt_succ_self j)
    exact Nat.succ_le_of_lt ((ih (Nat.lt_of_succ_lt hj)).trans_lt hlt)

/-- If all terms from index `N` onward lie within distance `< ε` of one another, then the
sequence has at most `N` `ε`-fluctuations. -/
theorem HasAtMostFluctuations.of_cauchy_bound {x : ℕ → α} {ε : ℝ} {N : ℕ}
    (h : ∀ m n, N ≤ m → N ≤ n → dist (x m) (x n) < ε) :
    HasAtMostFluctuations x ε N := by
  intro k n hn hdist
  by_contra hk
  have hlt : N < k := Nat.lt_of_not_ge hk
  let i : Fin k := ⟨N, hlt⟩
  have hNi : N ≤ n i.castSucc := strictMono_fin_ge_val hn i.castSucc
  have hNsucc : N ≤ n i.succ := hNi.trans (hn Fin.castSucc_lt_succ).le
  exact not_lt_of_ge (hdist i) (h (n i.castSucc) (n i.succ) hNi hNsucc)

/-- If all terms from index `N` onward lie within distance `< ε` of one another, then the
sequence has at most `N` `β`-separated `ε`-fluctuations for every `β`. -/
theorem HasAtMostFluctuationsAtDist.of_cauchy_bound {x : ℕ → α} {ε : ℝ} {N : ℕ} (β : ℕ → ℕ)
    (h : ∀ m n, N ≤ m → N ≤ n → dist (x m) (x n) < ε) :
    HasAtMostFluctuationsAtDist x ε β N :=
  (HasAtMostFluctuations.of_cauchy_bound h).hasAtMostFluctuationsAtDist β

/-! ### 2. Cauchy Characterizations via Fluctuation Bounds -/

/-- If for every `ε > 0` there exist an index-separation function `β` and a bound `N` such that
`x` has at most `N` `β`-separated `ε`-fluctuations, then `x` is Cauchy. -/
theorem cauchySeq_of_forall_exists_hasAtMostFluctuationsAtDist {x : ℕ → α}
    (h : ∀ ε > 0, ∃ (β : ℕ → ℕ) (N : ℕ), HasAtMostFluctuationsAtDist x ε β N) :
    CauchySeq x := by
  -- Step 1: Assume `x` is not Cauchy at scale `ε > 0` and extract a `(β, N)` bound at `ε / 2`.
  rw [_root_.Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨β, N, hfluc⟩ := h (ε / 2) (half_pos hε)
  by_contra hnot
  push Not at hnot
  -- Step 2: From any index `s`, find a later index `t ≥ max (s + 1) (β s)` with an `ε / 2` jump.
  have hstep : ∀ s : ℕ, ∃ t : ℕ, max (s + 1) (β s) ≤ t ∧ ε / 2 ≤ dist (x s) (x t) := by
    intro s
    obtain ⟨m, hm, n, hn, hmn⟩ := hnot (max (s + 1) (β s))
    by_cases hsm : ε / 2 ≤ dist (x s) (x m)
    · exact ⟨m, hm, hsm⟩
    · push Not at hsm
      refine ⟨n, hn, ?_⟩
      have htri := dist_triangle (x m) (x s) (x n)
      rw [dist_comm (x m) (x s)] at htri
      linarith
  -- Step 3: Iterate `nextIdx` to build `N + 1` `β`-separated `(ε / 2)`-fluctuations.
  choose nextIdx hnext_ge hnext_dist using hstep
  let u : ℕ → ℕ := fun j ↦ nextIdx^[j] 0
  have hu_succ : ∀ j, u (j + 1) = nextIdx (u j) :=
    fun j ↦ Function.iterate_succ_apply' nextIdx j 0
  have hu_lt : ∀ j, u j < u (j + 1) := by
    intro j
    rw [hu_succ]
    exact Nat.lt_of_succ_le ((le_max_left _ _).trans (hnext_ge (u j)))
  have hu_strict : StrictMono u := strictMono_nat_of_lt_succ hu_lt
  let n : Fin (N + 2) → ℕ := fun i ↦ u i.val
  have hn_strict : StrictMono n := fun i j hij ↦ hu_strict hij
  have hn_β : ∀ i : Fin (N + 1), β (n i.castSucc) ≤ n i.succ := by
    intro i
    change β (u i.val) ≤ u (i.val + 1)
    rw [hu_succ]
    exact (le_max_right _ _).trans (hnext_ge (u i.val))
  have hn_dist : ∀ i : Fin (N + 1), ε / 2 ≤ dist (x (n i.castSucc)) (x (n i.succ)) := by
    intro i
    change ε / 2 ≤ dist (x (u i.val)) (x (u (i.val + 1)))
    rw [hu_succ]
    exact hnext_dist (u i.val)
  have hle : N + 1 ≤ N := hfluc (N + 1) n hn_strict hn_β hn_dist
  omega

/-- A sequence in a pseudometric space is Cauchy if and only if it has finitely many
`ε`-fluctuations for every `ε > 0`. -/
theorem cauchySeq_iff_forall_exists_hasAtMostFluctuations {x : ℕ → α} :
    CauchySeq x ↔ ∀ ε > 0, ∃ N, HasAtMostFluctuations x ε N := by
  refine ⟨fun hc ε hε ↦ ?_, fun h ↦
    cauchySeq_of_forall_exists_hasAtMostFluctuationsAtDist fun ε hε ↦ ?_⟩
  · obtain ⟨N, hN⟩ := _root_.Metric.cauchySeq_iff.mp hc ε hε
    exact ⟨N, HasAtMostFluctuations.of_cauchy_bound fun m n hm hn ↦ hN m hm n hn⟩
  · obtain ⟨N, hN⟩ := h ε hε
    exact ⟨id, N, hN.hasAtMostFluctuationsAtDist id⟩

/-- Four-way equivalence characterizing Cauchy sequences in a pseudometric space via finite
fluctuation bounds at arbitrary or separated index scales. -/
theorem cauchySeq_tfae_fluctuations (x : ℕ → α) :
    [CauchySeq x,
      ∀ ε > 0, ∃ N, HasAtMostFluctuations x ε N,
      ∀ ε > 0, ∀ β : ℕ → ℕ, (∀ n, n < β n) → ∃ N, HasAtMostFluctuationsAtDist x ε β N,
      ∃ β : ℕ → ℕ, (∀ n, n < β n) ∧ ∀ ε > 0, ∃ N, HasAtMostFluctuationsAtDist x ε β N].TFAE := by
  tfae_have 1 → 2 := cauchySeq_iff_forall_exists_hasAtMostFluctuations.mp
  tfae_have 2 → 3 := by
    intro h ε hε β _
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, hN.hasAtMostFluctuationsAtDist β⟩
  tfae_have 3 → 4 := fun h ↦ ⟨(· + 1), Nat.lt_succ_self, fun ε hε ↦ h ε hε (· + 1) Nat.lt_succ_self⟩
  tfae_have 4 → 1 := by
    rintro ⟨β, _, h⟩
    exact cauchySeq_of_forall_exists_hasAtMostFluctuationsAtDist fun ε hε ↦
      let ⟨N, hN⟩ := h ε hε
      ⟨β, N, hN⟩
  tfae_finish

end PseudoMetricSpace

/-! ### 3. Normed-Space Scaling Equivalences -/

section NormedSpace

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive scalar multiplication scales the jump threshold proportionally in
`HasAtMostFluctuations`. -/
theorem hasAtMostFluctuations_smul_iff {x : ℕ → E} {c ε : ℝ} (hc : 0 < c) {N : ℕ} :
    HasAtMostFluctuations (fun n ↦ c • x n) (c * ε) N ↔ HasAtMostFluctuations x ε N := by
  have hdist_eq : ∀ p q : ℕ, c * ε ≤ dist (c • x p) (c • x q) ↔ ε ≤ dist (x p) (x q) := by
    intro p q
    rw [dist_smul₀, Real.norm_of_nonneg hc.le, mul_le_mul_iff_right₀ hc]
  simp only [hasAtMostFluctuations_iff, hdist_eq]

/-- Positive scalar multiplication scales the jump threshold proportionally in
`HasAtMostFluctuationsAtDist`. -/
theorem hasAtMostFluctuationsAtDist_smul_iff {x : ℕ → E} {c ε : ℝ} (hc : 0 < c)
    {β : ℕ → ℕ} {N : ℕ} :
    HasAtMostFluctuationsAtDist (fun n ↦ c • x n) (c * ε) β N ↔
      HasAtMostFluctuationsAtDist x ε β N := by
  have hdist_eq : ∀ p q : ℕ, c * ε ≤ dist (c • x p) (c • x q) ↔ ε ≤ dist (x p) (x q) := by
    intro p q
    rw [dist_smul₀, Real.norm_of_nonneg hc.le, mul_le_mul_iff_right₀ hc]
  simp only [hasAtMostFluctuationsAtDist_iff, hdist_eq]

/-- Inverse positive scalar multiplication divides the jump threshold proportionally in
`HasAtMostFluctuations`. -/
theorem hasAtMostFluctuations_inv_smul_iff {x : ℕ → E} {c ε : ℝ} (hc : 0 < c) {N : ℕ} :
    HasAtMostFluctuations (fun n ↦ c⁻¹ • x n) (ε / c) N ↔ HasAtMostFluctuations x ε N := by
  rw [div_eq_inv_mul]
  exact hasAtMostFluctuations_smul_iff (inv_pos.mpr hc)

/-- Inverse positive scalar multiplication divides the jump threshold proportionally in
`HasAtMostFluctuationsAtDist`. -/
theorem hasAtMostFluctuationsAtDist_inv_smul_iff {x : ℕ → E} {c ε : ℝ} (hc : 0 < c)
    {β : ℕ → ℕ} {N : ℕ} :
    HasAtMostFluctuationsAtDist (fun n ↦ c⁻¹ • x n) (ε / c) β N ↔
      HasAtMostFluctuationsAtDist x ε β N := by
  rw [div_eq_inv_mul]
  exact hasAtMostFluctuationsAtDist_smul_iff (inv_pos.mpr hc)

end NormedSpace

/-! ### 4. Nontrivial Positive, Negative, and Separation Examples -/

section Witnesses

/-- Positive example on `ℝ`: the constant zero sequence has `0` fluctuations of size `1`. -/
theorem hasAtMostFluctuations_const_zero_real :
    HasAtMostFluctuations (fun _ : ℕ ↦ (0 : ℝ)) 1 0 :=
  hasAtMostFluctuations_const 0 zero_lt_one

/-- Negative example on `ℝ`: the alternating `{0, 1}`-sequence has unboundedly many fluctuations
of size `1`. -/
theorem not_hasAtMostFluctuations_alternating_real (N : ℕ) :
    ¬ HasAtMostFluctuations (fun n : ℕ ↦ if Even n then (0 : ℝ) else 1) 1 N := by
  intro h
  let idx : Fin (N + 2) → ℕ := fun i ↦ i.val
  have hstrict : StrictMono idx := fun i j hij ↦ hij
  have hdist : ∀ i : Fin (N + 1),
      1 ≤ dist ((fun n : ℕ ↦ if Even n then (0 : ℝ) else 1) (idx i.castSucc))
        ((fun n : ℕ ↦ if Even n then (0 : ℝ) else 1) (idx i.succ)) := by
    intro i
    change 1 ≤ dist (if Even i.val then (0 : ℝ) else 1)
      (if Even (i.val + 1) then (0 : ℝ) else 1)
    by_cases he : Even i.val
    · have hne : ¬ Even (i.val + 1) := by
        rw [Nat.even_add_one]
        exact not_not.mpr he
      simp only [he, ↓reduceIte, hne, Real.dist_eq]
      norm_num
    · have he' : Even (i.val + 1) := by
        rw [Nat.even_add_one]
        exact he
      simp only [he, ↓reduceIte, he', Real.dist_eq]
      norm_num
  have hle : N + 1 ≤ N := h (N + 1) idx hstrict hdist
  omega

private lemma norm_sq_lp_two_finset {f : lp (fun _ : ℕ ↦ ℝ) 2} {s : Finset ℕ}
    (hsupp : ∀ j ∉ s, f j = 0) :
    ‖f‖ ^ (2 : ℝ) = ∑ j ∈ s, ‖f j‖ ^ (2 : ℝ) := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h := lp.norm_compl_sum_single hp f s
  have hzero : f - ∑ j ∈ s, lp.single 2 j (f j) = 0 := by
    ext j
    simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum, Finset.sum_apply, lp.single_apply,
      Finset.sum_pi_single, lp.coeFn_zero, Pi.zero_apply]
    by_cases hj : j ∈ s
    · simp [hj]
    · simp [hj, hsupp j hj]
  rw [hzero, lp.norm_zero, Real.zero_rpow (by norm_num)] at h
  have hp2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [hp2] at h
  linarith

private lemma lp_two_pair_sub_norm_sq_of_add_two_le {p q : ℕ} (hpq : p + 2 ≤ q) :
    ‖((lp.single (E := fun _ : ℕ ↦ ℝ) 2 p 1 - lp.single (E := fun _ : ℕ ↦ ℝ) 2 (p + 1) 1) -
      (lp.single (E := fun _ : ℕ ↦ ℝ) 2 q 1 -
        lp.single (E := fun _ : ℕ ↦ ℝ) 2 (q + 1) 1))‖ ^ (2 : ℝ) = 4 := by
  let u : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 :=
    fun n ↦ lp.single 2 n (1 : ℝ) - lp.single 2 (n + 1) (1 : ℝ)
  change ‖u p - u q‖ ^ (2 : ℝ) = 4
  let s : Finset ℕ := {p, p + 1, q, q + 1}
  have hdiff_supp : ∀ j ∉ s, (u p - u q) j = 0 := by
    intro j hj
    simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rcases hj with ⟨hjp, hjp1, hjq, hjq1⟩
    simp [u, Pi.single_eq_of_ne hjp, Pi.single_eq_of_ne hjp1,
      Pi.single_eq_of_ne hjq, Pi.single_eq_of_ne hjq1]
  rw [norm_sq_lp_two_finset hdiff_supp]
  have hnot1 : p ∉ ({p + 1, q, q + 1} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hnot2 : p + 1 ∉ ({q, q + 1} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hnot3 : q ∉ ({q + 1} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  simp only [s, Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_insert hnot3,
    Finset.sum_singleton]
  have val_p : (u p - u q) p = 1 := by
    simp [u, Pi.single_eq_same, Pi.single_eq_of_ne (by omega : p ≠ q),
      Pi.single_eq_of_ne (by omega : p ≠ q + 1)]
  have val_p1 : (u p - u q) (p + 1) = -1 := by
    simp [u, Pi.single_eq_same, Pi.single_eq_of_ne (by omega : p + 1 ≠ q),
      Pi.single_eq_of_ne (by omega : p + 1 ≠ q + 1)]
  have val_q : (u p - u q) q = -1 := by
    simp [u, Pi.single_eq_same, Pi.single_eq_of_ne (by omega : q ≠ p),
      Pi.single_eq_of_ne (by omega : q ≠ p + 1)]
  have val_q1 : (u p - u q) (q + 1) = 1 := by
    simp [u, Pi.single_eq_same, Pi.single_eq_of_ne (by omega : q + 1 ≠ p),
      Pi.single_eq_of_ne (by omega : q + 1 ≠ p + 1)]
  rw [val_p, val_p1, val_q, val_q1]
  norm_num

private lemma lp_two_pair_sub_norm_sq_succ (p : ℕ) :
    ‖((lp.single (E := fun _ : ℕ ↦ ℝ) 2 p 1 - lp.single (E := fun _ : ℕ ↦ ℝ) 2 (p + 1) 1) -
      (lp.single (E := fun _ : ℕ ↦ ℝ) 2 (p + 1) 1 -
        lp.single (E := fun _ : ℕ ↦ ℝ) 2 (p + 2) 1))‖ ^ (2 : ℝ) = 6 := by
  let u : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 :=
    fun n ↦ lp.single 2 n (1 : ℝ) - lp.single 2 (n + 1) (1 : ℝ)
  change ‖u p - u (p + 1)‖ ^ (2 : ℝ) = 6
  let s : Finset ℕ := {p, p + 1, p + 2}
  have hdiff_supp : ∀ j ∉ s, (u p - u (p + 1)) j = 0 := by
    intro j hj
    simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rcases hj with ⟨hjp, hjp1, hjp2⟩
    simp [u, Pi.single_eq_of_ne hjp, Pi.single_eq_of_ne hjp1, Pi.single_eq_of_ne hjp2]
  rw [norm_sq_lp_two_finset hdiff_supp]
  have hnot1 : p ∉ ({p + 1, p + 2} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hnot2 : p + 1 ∉ ({p + 2} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  simp only [s, Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton]
  have val_p : (u p - u (p + 1)) p = 1 := by
    simp [u, Pi.single_eq_same, Pi.single_eq_of_ne (by omega : p ≠ p + 2)]
  have val_p1 : (u p - u (p + 1)) (p + 1) = -2 := by
    simp only [u, lp.coeFn_sub, Pi.sub_apply, lp.single_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (by omega : p + 1 ≠ p),
      Pi.single_eq_of_ne (by omega : p + 1 ≠ p + 2), zero_sub, sub_zero]
    norm_num
  have val_p2 : (u p - u (p + 1)) (p + 2) = 1 := by
    simp [u, Pi.single_eq_same]
  rw [val_p, val_p1, val_p2]
  norm_num

/-- Separation result in `ℓ²(ℕ)`: the sequence `x n = (9 / 20) • (eₙ - eₙ₊₁)` has `0`
fluctuations of size `1` at additive index separation `β n = n + 2`, yet has unboundedly many
unconstrained fluctuations of size `1`. -/
theorem exists_lp_two_zero_fluctuationsAtDist_two_and_unbounded :
    let x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 :=
      fun n ↦ (9 / 20 : ℝ) • (lp.single 2 n (1 : ℝ) - lp.single 2 (n + 1) (1 : ℝ))
    HasAtMostFluctuationsAtDist x 1 (· + 2) 0 ∧ ∀ N, ¬ HasAtMostFluctuations x 1 N := by
  dsimp only
  let u : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 :=
    fun n ↦ lp.single 2 n (1 : ℝ) - lp.single 2 (n + 1) (1 : ℝ)
  let x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ (9 / 20 : ℝ) • u n
  refine ⟨?_, ?_⟩
  · -- Step 1: Any `(n + 2)`-separated pair has `‖u p - u q‖ = 2`, so `dist (x p) (x q) = 9 / 10`.
    refine HasAtMostFluctuationsAtDist.mono_bound ?_ (le_refl 0)
    intro k n _hn hβ hdist
    by_cases hk : 0 < k
    · exfalso
      let i : Fin k := ⟨0, hk⟩
      have hsep : n i.castSucc + 2 ≤ n i.succ := hβ i
      set p := n i.castSucc
      set q := n i.succ
      have hsq : ‖u p - u q‖ ^ (2 : ℝ) = 4 := lp_two_pair_sub_norm_sq_of_add_two_le hsep
      have hnorm_u : ‖u p - u q‖ = 2 := by
        have hnn : 0 ≤ ‖u p - u q‖ := norm_nonneg _
        have hmul : ‖u p - u q‖ * ‖u p - u q‖ = 2 * 2 := by
          norm_num
          simpa [Real.rpow_two, sq] using hsq
        exact (mul_self_inj hnn (by norm_num)).mp hmul
      have hdist_x : dist (x p) (x q) = 9 / 10 := by
        change dist ((9 / 20 : ℝ) • u p) ((9 / 20 : ℝ) • u q) = 9 / 10
        rw [dist_smul₀, dist_eq_norm, hnorm_u]
        norm_num
      have h1 := hdist i
      change 1 ≤ dist (x p) (x q) at h1
      linarith
    · omega
  · -- Step 2: Adjacent pairs satisfy `‖u p - u (p + 1)‖² = 6`, giving `N + 1` jumps of size `≥ 1`.
    intro N hfluc
    let idx : Fin (N + 2) → ℕ := fun i ↦ i.val
    have hstrict : StrictMono idx := fun i j hij ↦ hij
    have hdist : ∀ i : Fin (N + 1), 1 ≤ dist (x (idx i.castSucc)) (x (idx i.succ)) := by
      intro i
      set p := i.val
      change 1 ≤ dist (x p) (x (p + 1))
      have hsq : ‖u p - u (p + 1)‖ ^ (2 : ℝ) = 6 := lp_two_pair_sub_norm_sq_succ p
      have hge : (20 / 9 : ℝ) ≤ ‖u p - u (p + 1)‖ := by
        have hnn : 0 ≤ ‖u p - u (p + 1)‖ := norm_nonneg _
        have hmul : (20 / 9 : ℝ) * (20 / 9) ≤ ‖u p - u (p + 1)‖ * ‖u p - u (p + 1)‖ := by
          have h6 : ‖u p - u (p + 1)‖ * ‖u p - u (p + 1)‖ = 6 := by
            simpa [Real.rpow_two, sq] using hsq
          rw [h6]
          norm_num
        exact (mul_self_le_mul_self_iff (by norm_num : (0 : ℝ) ≤ 20 / 9) hnn).mpr hmul
      change 1 ≤ dist ((9 / 20 : ℝ) • u p) ((9 / 20 : ℝ) • u (p + 1))
      rw [dist_smul₀, dist_eq_norm]
      have hc : ‖(9 / 20 : ℝ)‖ = 9 / 20 := by norm_num
      rw [hc]
      linarith
    have hle : N + 1 ≤ N := hfluc (N + 1) idx hstrict hdist
    omega

end Witnesses

end PaperLib.Metric
