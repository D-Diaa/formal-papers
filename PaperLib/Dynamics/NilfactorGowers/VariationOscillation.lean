module

public import PaperLib.Analysis.BoundedVariation.PVariation.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.Topology.Instances.ENat

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Quantitative $r$-Variation, Oscillation, $\lambda$-Jump Counting, and Variational Convergence

Extended-real $r$-variation, truncated oscillation, $\lambda$-jump counting, and maximal-supremum
functionals along subsets $\mathbb{I} \subseteq \mathbb{N}$ for complex sequences and measurable
function families, bridged to Wiener's `ePVariationOn`, with measurability, maximal and jump
domination, quantitative $O(1/N)$ rate and harmonic-jump divergence criteria, and
dense-subspace-free pointwise and $L^p(\mu)$ convergence.

## Main declarations
- `rVariationSeminorm`, `rVariationFunctional`, `rVariationSeminorm_eq_ePVariationOn_rpow`:
  $r$-variation and exact bridge to Wiener's `ePVariationOn`.
- `oscillationOperator`, `oscillationFunctional`, `IsJumpChain`, `exists_isJumpChain_two`,
  `exists_not_isJumpChain_one`, `jumpCountingFunction`, `jumpCountingFunctional`,
  `maximalSupSeminorm`, `maximalSupFunctional`: oscillation, $\lambda$-jumps, and maximal sup.
- `measurable_{rVariation,oscillation,jumpCounting,maximalSup}Functional`: measurability.
- `lpAddConst_ofReal_eq`, `eLpNorm_maximalSupFunctional_le`,
  `eLpNorm_maximalSupFunctional_operator_le`,
  `rpow_mul_jumpCountingFunction_le_rVariationSeminorm_rpow`: maximal and jump domination.
- `rVariationSeminorm_le_of_norm_sub_le_div`, `cesaro_two_periodic_norm_sub_le`,
  `cesaro_two_periodic_limit`, `rVariationSeminorm_eq_top_of_harmonic_jumps`: $O(1/N)$ rate,
  $2$-periodic Cesàro bounds, and harmonic divergence for $0 < r \le 1$.
- `cauchySeq_of_rVariationSeminorm_lt_top`, `exists_tendsto_of_rVariationSeminorm_lt_top`,
  `ae_rVariationSeminorm_lt_top_of_eLpNorm_lt_top`,
  `exists_tendsto_ae_and_eLpNorm_of_rVariation`,
  `exists_tendsto_ae_and_eLpNorm_operator_of_rVariation`: Cauchy, $\mu$-a.e., and $L^p(\mu)$
  convergence without dense subspaces.
-/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Core Extended-Real Functionals and Wiener $p$-Variation Bridge -/

section CoreFunctionals

/-- Extended-real $r$-variation $\mathcal{V}^r(a_N : N \in \mathbb{I}) \in [0, \infty]$ of a
complex sequence $(a_N)_{N \in \mathbb{N}}$ along $\mathbb{I} \subseteq \mathbb{N}$. -/
noncomputable def rVariationSeminorm (Idx : Set ℕ) (r : ℝ) (a : ℕ → ℂ) : ℝ≥0∞ :=
  ⨆ (K : ℕ) (_ : 1 ≤ K) (s : Fin (K + 1) → ℕ) (_ : StrictMono s) (_ : ∀ j, s j ∈ Idx),
    (∑ j : Fin K, ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ r) ^ (1 / r)

theorem rVariationSeminorm_def (Idx : Set ℕ) (r : ℝ) (a : ℕ → ℂ) :
    rVariationSeminorm Idx r a =
      ⨆ (K : ℕ) (_ : 1 ≤ K) (s : Fin (K + 1) → ℕ) (_ : StrictMono s)
        (_ : ∀ j, s j ∈ Idx),
        (∑ j : Fin K, ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ r) ^ (1 / r) := rfl

/-- The sum of $r$-powers of increments along any strictly increasing tuple in $\mathbb{I}$ is
bounded by $\mathcal{V}^r(a_N : N \in \mathbb{I})^r$. -/
theorem sum_rpow_le_rVariationSeminorm_rpow (Idx : Set ℕ) {r : ℝ} (hr : 0 < r) (a : ℕ → ℂ)
    {K : ℕ} (hK : 1 ≤ K) {s : Fin (K + 1) → ℕ} (hs : StrictMono s)
    (hmem : ∀ j, s j ∈ Idx) :
    ∑ j : Fin K, ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ r ≤
      rVariationSeminorm Idx r a ^ r := by
  set S : ℝ≥0∞ := ∑ j : Fin K, ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ r
  have hle : S ^ (1 / r) ≤ rVariationSeminorm Idx r a :=
    le_iSup_of_le K <| le_iSup_of_le hK <| le_iSup_of_le s <|
      le_iSup_of_le hs <| le_iSup_of_le hmem le_rfl
  calc S = (S ^ (1 / r)) ^ r := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one]
    _ ≤ rVariationSeminorm Idx r a ^ r := ENNReal.rpow_le_rpow hle hr.le

/-- Exact bridge identifying `rVariationSeminorm` with Wiener's `ePVariationOn` raised to $1 / r$
for every $r > 0$. -/
theorem rVariationSeminorm_eq_ePVariationOn_rpow {Idx : Set ℕ} {r : ℝ} (hr : 0 < r)
    (a : ℕ → ℂ) :
    rVariationSeminorm Idx r a = (ePVariationOn r a Idx) ^ (1 / r) := by
  have h1r : 0 ≤ 1 / r := one_div_nonneg.mpr hr.le
  apply le_antisymm
  · refine iSup_le fun K ↦ iSup_le fun _ ↦ iSup_le fun s ↦ iSup_le fun hs ↦
      iSup_le fun hmem ↦ ENNReal.rpow_le_rpow ?_ h1r
    let u : ℕ → ℕ := fun i ↦
      if hi : i ≤ K then s ⟨i, Nat.lt_succ_of_le hi⟩ else s (Fin.last K)
    have hu_mono : MonotoneOn u (Iic K) := fun i hi j hj hij ↦ by
      simp only [u, mem_Iic.mp hi, mem_Iic.mp hj, ↓reduceDIte]
      exact hs.monotone (Fin.mk_le_mk.mpr hij)
    have hsum : (∑ j : Fin K, ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ r) =
        ∑ i ∈ Finset.range K, edist (a (u (i + 1))) (a (u i)) ^ r := by
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ edist (a (u (i + 1))) (a (u i)) ^ r) K]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj1 : j.1 + 1 ≤ K := j.2
      have hj0 : j.1 ≤ K := Nat.le_of_lt j.2
      simp only [u, hj1, hj0, ↓reduceDIte, edist_dist, dist_eq_norm, Fin.succ, Fin.castSucc,
        Fin.castAdd, Fin.castLE]
    exact hsum ▸ ePVariationOn.sum_le_of_monotoneOn_Iic hu_mono fun i hi ↦ by
      simp only [u, hi, ↓reduceDIte]; exact hmem _
  · suffices h : ePVariationOn r a Idx ≤ rVariationSeminorm Idx r a ^ r by
      calc (ePVariationOn r a Idx) ^ (1 / r)
          ≤ (rVariationSeminorm Idx r a ^ r) ^ (1 / r) := ENNReal.rpow_le_rpow h h1r
        _ = rVariationSeminorm Idx r a := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one]
    rw [ePVariationOn_eq_strictMonoOn hr]
    refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · let s : Fin (n + 1) → ℕ := fun j ↦ u j.1
      have hsum : (∑ i ∈ Finset.range n, edist (a (u (i + 1))) (a (u i)) ^ r) =
          ∑ j : Fin n, ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ r := by
        rw [← Fin.sum_univ_eq_sum_range (fun i ↦ edist (a (u (i + 1))) (a (u i)) ^ r) n]
        exact Finset.sum_congr rfl fun j _ ↦ by
          simp only [s, edist_dist, dist_eq_norm, Fin.val_succ, Fin.val_castSucc]
      exact hsum ▸ sum_rpow_le_rVariationSeminorm_rpow Idx hr a hn
        (fun i j hij ↦ hu_mono (Nat.le_of_lt_succ i.2) (Nat.le_of_lt_succ j.2) hij)
        (fun j ↦ hu_mem j.1 (Nat.le_of_lt_succ j.2))

/-- Pointwise $r$-variation functional $\mathcal{V}^r(A_N : N \in \mathbb{I}) : X \to [0, \infty]$
of a family of complex-valued functions $(A_N)_{N \in \mathbb{N}}$. -/
noncomputable def rVariationFunctional {X : Type*} (Idx : Set ℕ) (r : ℝ)
    (A : ℕ → X → ℂ) (x : X) : ℝ≥0∞ :=
  rVariationSeminorm Idx r (fun N ↦ A N x)

@[simp, grind =]
theorem rVariationFunctional_apply {X : Type*} (Idx : Set ℕ) (r : ℝ)
    (A : ℕ → X → ℂ) (x : X) :
    rVariationFunctional Idx r A x = rVariationSeminorm Idx r (fun N ↦ A N x) := rfl

/-- Truncated oscillation $\mathcal{O}_{I, J}(a_N : N \in \mathbb{I}) \in [0, \infty]$ along
$\mathbb{I} \subseteq \mathbb{N}$ and a tuple $I = (I_0, \dots, I_J)$. -/
noncomputable def oscillationOperator (Idx : Set ℕ) (J : ℕ) (seq : Fin (J + 1) → ℕ)
    (a : ℕ → ℂ) : ℝ≥0∞ :=
  (∑ j : Fin J,
    ⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ Idx),
      ENNReal.ofReal ‖a N - a (seq j.castSucc)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)

theorem oscillationOperator_def (Idx : Set ℕ) (J : ℕ) (seq : Fin (J + 1) → ℕ)
    (a : ℕ → ℂ) :
    oscillationOperator Idx J seq a =
      (∑ j : Fin J,
        ⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ Idx),
          ENNReal.ofReal ‖a N - a (seq j.castSucc)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := rfl

/-- Pointwise truncated oscillation functional $\mathcal{O}_{I, J}(A_N : N \in \mathbb{I})$. -/
noncomputable def oscillationFunctional {X : Type*} (Idx : Set ℕ) (J : ℕ)
    (seq : Fin (J + 1) → ℕ) (A : ℕ → X → ℂ) (x : X) : ℝ≥0∞ :=
  oscillationOperator Idx J seq (fun N ↦ A N x)

@[simp, grind =] theorem oscillationFunctional_apply {X : Type*} (Idx : Set ℕ) (J : ℕ)
    (seq : Fin (J + 1) → ℕ) (A : ℕ → X → ℂ) (x : X) :
    oscillationFunctional Idx J seq A x = oscillationOperator Idx J seq (fun N ↦ A N x) := rfl

/-- Index tuples $s, t : \mathrm{Fin}\,J \to \mathbb{N}$ form a $\lambda$-jump chain in
$\mathbb{I} \subseteq \mathbb{N}$ for $a : \mathbb{N} \to \mathbb{C}$ when $s_j, t_j \in
\mathbb{I}$, $s_j < t_j$, $t_i \le s_j$ ($i < j$), and $\lvert a_{t_j} - a_{s_j} \rvert >
\lambda$. -/
def IsJumpChain (Idx : Set ℕ) (lam : ℝ) (a : ℕ → ℂ) (J : ℕ)
    (s t : Fin J → ℕ) : Prop :=
  (∀ j : Fin J, s j ∈ Idx ∧ t j ∈ Idx) ∧ (∀ j : Fin J, s j < t j) ∧
    (∀ i j : Fin J, i < j → t i ≤ s j) ∧ (∀ j : Fin J, lam < ‖a (t j) - a (s j)‖)

theorem isJumpChain_def (Idx : Set ℕ) (lam : ℝ) (a : ℕ → ℂ) (J : ℕ)
    (s t : Fin J → ℕ) :
    IsJumpChain Idx lam a J s t =
      ((∀ j : Fin J, s j ∈ Idx ∧ t j ∈ Idx) ∧ (∀ j : Fin J, s j < t j) ∧
        (∀ i j : Fin J, i < j → t i ≤ s j) ∧
        (∀ j : Fin J, lam < ‖a (t j) - a (s j)‖)) := rfl

@[simp, grind =] theorem isJumpChain_iff (Idx : Set ℕ) (lam : ℝ) (a : ℕ → ℂ) (J : ℕ)
    (s t : Fin J → ℕ) :
    IsJumpChain Idx lam a J s t ↔
      (∀ j : Fin J, s j ∈ Idx ∧ t j ∈ Idx) ∧ (∀ j : Fin J, s j < t j) ∧
        (∀ i j : Fin J, i < j → t i ≤ s j) ∧
        (∀ j : Fin J, lam < ‖a (t j) - a (s j)‖) := Iff.rfl

/-- Positive non-vacuity witness for `IsJumpChain` of length $J = 2$. -/
theorem exists_isJumpChain_two :
    ∃ (a : ℕ → ℂ) (s t : Fin 2 → ℕ),
      IsJumpChain {N : ℕ | 1 ≤ N} (1 / 2 : ℝ) a 2 s t :=
  ⟨fun n ↦ if n % 2 = 0 then (1 : ℂ) else 0, ![1, 2], ![2, 3],
    fun j ↦ by fin_cases j <;> simp, fun j ↦ by fin_cases j <;> decide,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢,
    fun j ↦ by fin_cases j <;> norm_num⟩

/-- Negative non-tautology witness for `IsJumpChain` on a step-$1/3$ sequence. -/
theorem exists_not_isJumpChain_one :
    ∃ a : ℕ → ℂ, ¬ IsJumpChain Set.univ (1 / 2 : ℝ) a 1 ![1] ![2] := by
  refine ⟨fun n ↦ (n : ℂ) / 3, fun h ↦ ?_⟩
  have h0 := h.2.2.2 0; simp only [Matrix.cons_val_zero] at h0
  rw [show (((2 : ℕ) : ℂ) / 3 - ((1 : ℕ) : ℂ) / 3) = ((1 / 3 : ℝ) : ℂ) by
      push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h0
  linarith

/-- The $\lambda$-jump counting number $N_\lambda(a_N : N \in \mathbb{I}) \in \mathbb{N}_\infty$,
the supremum of all $J \ge 1$ admitting a $\lambda$-jump chain in $\mathbb{I}$. -/
noncomputable def jumpCountingFunction (Idx : Set ℕ) (lam : ℝ) (a : ℕ → ℂ) : ℕ∞ :=
  ⨆ (J : ℕ) (_ : 1 ≤ J) (s : Fin J → ℕ) (t : Fin J → ℕ)
    (_ : IsJumpChain Idx lam a J s t), (J : ℕ∞)

theorem jumpCountingFunction_def (Idx : Set ℕ) (lam : ℝ) (a : ℕ → ℂ) :
    jumpCountingFunction Idx lam a =
      ⨆ (J : ℕ) (_ : 1 ≤ J) (s : Fin J → ℕ) (t : Fin J → ℕ)
        (_ : IsJumpChain Idx lam a J s t), (J : ℕ∞) := rfl

/-- Pointwise $\lambda$-jump counting functional $N_\lambda(A_N : N \in \mathbb{I})$. -/
noncomputable def jumpCountingFunctional {X : Type*} (Idx : Set ℕ) (lam : ℝ)
    (A : ℕ → X → ℂ) (x : X) : ℕ∞ :=
  jumpCountingFunction Idx lam (fun N ↦ A N x)

@[simp, grind =] theorem jumpCountingFunctional_apply {X : Type*} (Idx : Set ℕ) (lam : ℝ)
    (A : ℕ → X → ℂ) (x : X) :
    jumpCountingFunctional Idx lam A x = jumpCountingFunction Idx lam (fun N ↦ A N x) := rfl

/-- Extended-real maximal supremum $\sup_{N \in \mathbb{I}} \lvert a_N \rvert \in [0, \infty]$. -/
noncomputable def maximalSupSeminorm (Idx : Set ℕ) (a : ℕ → ℂ) : ℝ≥0∞ :=
  ⨆ (N : ℕ) (_ : N ∈ Idx), ENNReal.ofReal ‖a N‖

theorem maximalSupSeminorm_def (Idx : Set ℕ) (a : ℕ → ℂ) :
    maximalSupSeminorm Idx a = ⨆ (N : ℕ) (_ : N ∈ Idx), ENNReal.ofReal ‖a N‖ := rfl

/-- Pointwise maximal supremum functional $A^*(x) = \sup_{N \in \mathbb{I}} \lvert A_N(x) \rvert$.
-/
noncomputable def maximalSupFunctional {X : Type*} (Idx : Set ℕ)
    (A : ℕ → X → ℂ) (x : X) : ℝ≥0∞ :=
  maximalSupSeminorm Idx (fun N ↦ A N x)

@[simp, grind =] theorem maximalSupFunctional_apply {X : Type*} (Idx : Set ℕ)
    (A : ℕ → X → ℂ) (x : X) :
    maximalSupFunctional Idx A x = maximalSupSeminorm Idx (fun N ↦ A N x) := rfl

end CoreFunctionals

/-! ### 2. Constancy, `EqOn`, and Measurability -/

section ConstancyAndMeasurability

/-- A constant sequence has zero $r$-variation for every $r > 0$. -/
theorem rVariationSeminorm_const_of_pos (Idx : Set ℕ) {r : ℝ} (hr : 0 < r) (c : ℂ) :
    rVariationSeminorm Idx r (fun _ ↦ c) = 0 := by
  rw [rVariationSeminorm_eq_ePVariationOn_rpow hr, ePVariationOn_const hr,
    ENNReal.zero_rpow_of_pos (one_div_pos.mpr hr)]

/-- A constant sequence has zero truncated oscillation. -/
theorem oscillationOperator_const (Idx : Set ℕ) (J : ℕ) (seq : Fin (J + 1) → ℕ) (c : ℂ) :
    oscillationOperator Idx J seq (fun _ ↦ c) = 0 := by
  rw [oscillationOperator_def]
  have hsum : (∑ j : Fin J,
      ⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ Idx),
        ENNReal.ofReal ‖c - c‖ ^ (2 : ℝ)) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ nonpos_iff_eq_zero.mp <| iSup_le fun _ ↦ iSup_le fun _ ↦ by
      simp [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hsum, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- A constant sequence has zero $\lambda$-jump count for every $\lambda \ge 0$. -/
theorem jumpCountingFunction_const_of_nonneg (Idx : Set ℕ) {lam : ℝ}
    (hlam : 0 ≤ lam) (c : ℂ) :
    jumpCountingFunction Idx lam (fun _ ↦ c) = 0 := by
  rw [jumpCountingFunction_def, ← nonpos_iff_eq_zero]
  refine iSup_le fun _ ↦ iSup_le fun hJ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦
    iSup_le fun hc ↦ ?_
  have hlt := hc.2.2.2 ⟨0, hJ⟩; simp only [sub_self, norm_zero] at hlt; linarith

/-- Function families agreeing pointwise along $\mathbb{I}$ have equal `rVariationFunctional`. -/
theorem rVariationFunctional_eq_of_eqOn {X : Type*} {Idx : Set ℕ} {r : ℝ}
    {A B : ℕ → X → ℂ} (h : ∀ N, N ∈ Idx → ∀ x, A N x = B N x) :
    rVariationFunctional Idx r A = rVariationFunctional Idx r B := by
  ext x
  refine iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun s ↦ iSup_congr fun _ ↦
    iSup_congr fun hs ↦ congrArg (· ^ (1 / r)) <| Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only; rw [h (s j.succ) (hs j.succ) x, h (s j.castSucc) (hs j.castSucc) x]

/-- Function families agreeing pointwise along $\mathbb{I}$ have equal `oscillationFunctional`. -/
theorem oscillationFunctional_eq_of_eqOn {X : Type*} {Idx : Set ℕ} {J : ℕ}
    {seq : Fin (J + 1) → ℕ} (hseq : ∀ j, seq j ∈ Idx) {A B : ℕ → X → ℂ}
    (h : ∀ N, N ∈ Idx → ∀ x, A N x = B N x) :
    oscillationFunctional Idx J seq A = oscillationFunctional Idx J seq B := by
  ext x
  refine congrArg (· ^ (1 / 2 : ℝ)) <| Finset.sum_congr rfl fun j _ ↦
    iSup_congr fun N ↦ iSup_congr fun hN ↦ ?_
  dsimp only; rw [h N hN.2.2 x, h (seq j.castSucc) (hseq j.castSucc) x]

/-- Function families agreeing pointwise along $\mathbb{I}$ have equal
`jumpCountingFunctional`. -/
theorem jumpCountingFunctional_eq_of_eqOn {X : Type*} {Idx : Set ℕ} {lam : ℝ}
    {A B : ℕ → X → ℂ} (h : ∀ N, N ∈ Idx → ∀ x, A N x = B N x) :
    jumpCountingFunctional Idx lam A = jumpCountingFunctional Idx lam B := by
  ext x
  refine iSup_congr fun J ↦ iSup_congr fun _ ↦ iSup_congr fun s ↦ iSup_congr fun t ↦ ?_
  have hiff : IsJumpChain Idx lam (fun N ↦ A N x) J s t ↔
      IsJumpChain Idx lam (fun N ↦ B N x) J s t :=
    ⟨fun ⟨hm, hlt, hle, hj⟩ ↦ ⟨hm, hlt, hle, fun j ↦ by
      dsimp only; rw [← h (t j) (hm j).2 x, ← h (s j) (hm j).1 x]; exact hj j⟩,
     fun ⟨hm, hlt, hle, hj⟩ ↦ ⟨hm, hlt, hle, fun j ↦ by
      dsimp only; rw [h (t j) (hm j).2 x, h (s j) (hm j).1 x]; exact hj j⟩⟩
  simp only [hiff]

/-- The $r$-variation functional of a family of measurable functions is measurable for every
$r \in \mathbb{R}$. -/
theorem measurable_rVariationFunctional {X : Type*} [MeasurableSpace X] (Idx : Set ℕ) (r : ℝ)
    {A : ℕ → X → ℂ} (hA : ∀ N ∈ Idx, Measurable (A N)) :
    Measurable (rVariationFunctional Idx r A) := by
  change Measurable fun x ↦ rVariationSeminorm Idx r (fun N ↦ A N x)
  simp only [rVariationSeminorm_def]
  refine Measurable.iSup fun K ↦ ?_
  by_cases hK : 1 ≤ K
  · simp only [ciSup_pos hK]
    refine Measurable.iSup fun s ↦ ?_
    by_cases hs : StrictMono s
    · simp only [ciSup_pos hs]
      by_cases hmem : ∀ j, s j ∈ Idx
      · simp only [ciSup_pos hmem]
        refine (Finset.measurable_sum Finset.univ fun j _ ↦ ?_).pow_const (1 / r)
        exact (((hA _ (hmem j.succ)).sub
          (hA _ (hmem j.castSucc))).norm.ennreal_ofReal).pow_const r
      · simp [hmem]
    · simp [hs]
  · simp [hK]

/-- The truncated oscillation functional of a family of measurable functions is measurable. -/
theorem measurable_oscillationFunctional {X : Type*} [MeasurableSpace X] (Idx : Set ℕ) (J : ℕ)
    (seq : Fin (J + 1) → ℕ) {A : ℕ → X → ℂ} (hA : ∀ N, Measurable (A N)) :
    Measurable (oscillationFunctional Idx J seq A) := by
  change Measurable fun x ↦ oscillationOperator Idx J seq (fun N ↦ A N x)
  simp only [oscillationOperator_def]
  refine (Finset.measurable_sum Finset.univ fun j _ ↦ ?_).pow_const (1 / 2)
  refine Measurable.iSup fun N ↦ ?_
  by_cases hN : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ Idx
  · simp only [ciSup_pos hN]
    exact (((hA N).sub (hA (seq j.castSucc))).norm.ennreal_ofReal).pow_const 2
  · simp [hN]

/-- The $\lambda$-jump counting functional of a family of measurable functions is measurable. -/
theorem measurable_jumpCountingFunctional {X : Type*} [MeasurableSpace X] (Idx : Set ℕ)
    (lam : ℝ) {A : ℕ → X → ℂ} (hA : ∀ N ∈ Idx, Measurable (A N)) :
    Measurable (jumpCountingFunctional Idx lam A) := by
  have hchain : ∀ J : ℕ, MeasurableSet {x : X | 1 ≤ J ∧ ∃ s t : Fin J → ℕ,
      IsJumpChain Idx lam (fun N ↦ A N x) J s t} := fun J ↦ by
    by_cases hJ : 1 ≤ J
    · simp only [hJ, true_and, ofPred_exists]
      refine MeasurableSet.iUnion fun s ↦ MeasurableSet.iUnion fun t ↦ ?_
      by_cases hst : (∀ j : Fin J, s j ∈ Idx ∧ t j ∈ Idx) ∧ (∀ j : Fin J, s j < t j) ∧
          (∀ i j : Fin J, i < j → t i ≤ s j)
      · rw [show {x : X | IsJumpChain Idx lam (fun N ↦ A N x) J s t} =
            ⋂ j : Fin J, {x : X | lam < ‖A (t j) x - A (s j) x‖} by
          ext x; simp only [isJumpChain_iff, mem_ofPred_eq, mem_iInter]
          exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨hst.1, hst.2.1, hst.2.2, h⟩⟩]
        exact MeasurableSet.iInter fun j ↦
          measurableSet_lt measurable_const ((hA _ (hst.1 j).2).sub (hA _ (hst.1 j).1)).norm
      · rw [show {x : X | IsJumpChain Idx lam (fun N ↦ A N x) J s t} = ∅ by
          ext x; simp only [isJumpChain_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          exact fun h ↦ hst ⟨h.1, h.2.1, h.2.2.1⟩]
        exact MeasurableSet.empty
    · simp [hJ]
  have hle : ∀ k : ℕ,
      MeasurableSet {x : X | jumpCountingFunctional Idx lam A x ≤ k} := fun k ↦ by
    rw [show {x : X | jumpCountingFunctional Idx lam A x ≤ k} =
        ⋂ (J : ℕ) (_ : k < J),
          {x : X | 1 ≤ J ∧ ∃ s t : Fin J → ℕ,
            IsJumpChain Idx lam (fun N ↦ A N x) J s t}ᶜ by
      ext x
      simp only [jumpCountingFunctional_apply, jumpCountingFunction_def, mem_ofPred_eq,
        iSup_le_iff, Nat.cast_le, mem_iInter, mem_compl_iff]
      exact ⟨fun h J hJk ⟨hJ1, s, t, hc⟩ ↦ (not_le_of_gt hJk) (h J hJ1 s t hc),
        fun h J hJ1 s t hc ↦ le_of_not_gt fun hJk ↦ h J hJk ⟨hJ1, s, t, hc⟩⟩]
    exact MeasurableSet.iInter fun J ↦ MeasurableSet.iInter fun _ ↦ (hchain J).compl
  refine measurable_to_countable fun y ↦ ?_
  cases jumpCountingFunctional Idx lam A y with
  | top =>
    rw [show jumpCountingFunctional Idx lam A ⁻¹' {⊤} =
        ⋂ k : ℕ, {x : X | jumpCountingFunctional Idx lam A x ≤ k}ᶜ by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq, not_le]
      exact ⟨fun hx k ↦ hx ▸ ENat.natCast_lt_top k, fun hx ↦ eq_top_iff.mpr <|
        le_of_not_gt fun h ↦ let ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp h.ne; (hx k).ne hk⟩]
    exact MeasurableSet.iInter fun k ↦ (hle k).compl
  | coe k =>
    cases k with
    | zero =>
      rw [show jumpCountingFunctional Idx lam A ⁻¹' {((0 : ℕ) : ℕ∞)} =
          {x : X | jumpCountingFunctional Idx lam A x ≤ (0 : ℕ)} by
        ext x; simp [nonpos_iff_eq_zero]]
      exact hle 0
    | succ m =>
      rw [show jumpCountingFunctional Idx lam A ⁻¹' {((m + 1 : ℕ) : ℕ∞)} =
          {x : X | jumpCountingFunctional Idx lam A x ≤ (m + 1 : ℕ)} \
            {x : X | jumpCountingFunctional Idx lam A x ≤ (m : ℕ)} by
        ext x
        simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_ofPred_eq, not_le]
        refine ⟨fun hx ↦ ⟨hx.le, hx ▸ Nat.cast_lt.mpr (Nat.lt_succ_self m)⟩,
          fun ⟨h1, h2⟩ ↦ ?_⟩
        obtain ⟨n, hn⟩ :=
          ENat.ne_top_iff_exists.mp (lt_of_le_of_lt h1 (ENat.natCast_lt_top _)).ne
        rw [← hn] at h1 h2 ⊢
        exact congrArg Nat.cast (Nat.le_antisymm (Nat.cast_le.mp h1) (Nat.cast_lt.mp h2))]
      exact (hle (m + 1)).diff (hle m)

/-- The maximal supremum functional of a family of measurable functions is measurable. -/
theorem measurable_maximalSupFunctional {X : Type*} [MeasurableSpace X] (Idx : Set ℕ)
    {A : ℕ → X → ℂ} (hA : ∀ N ∈ Idx, Measurable (A N)) :
    Measurable (maximalSupFunctional Idx A) := by
  change Measurable fun x ↦ maximalSupSeminorm Idx (fun N ↦ A N x)
  simp only [maximalSupSeminorm_def]
  refine Measurable.iSup fun N ↦ ?_
  by_cases hN : N ∈ Idx
  · simp only [ciSup_pos hN]; exact (hA N hN).norm.ennreal_ofReal
  · simp [hN]

end ConstancyAndMeasurability

/-! ### 3. Maximal Domination and $\lambda$-Jump Domination -/

section MaximalAndJumpDomination

/-- Any single difference $\lvert a_N - a_M \rvert$ for $N, M \in \mathbb{I}$ is bounded by
$\mathcal{V}^r(a_N : N \in \mathbb{I})$ for $r > 0$. -/
theorem ofReal_norm_sub_le_rVariationSeminorm (Idx : Set ℕ) {r : ℝ} (hr : 0 < r)
    (a : ℕ → ℂ) {N M : ℕ} (hN : N ∈ Idx) (hM : M ∈ Idx) :
    ENNReal.ofReal ‖a N - a M‖ ≤ rVariationSeminorm Idx r a := by
  rw [rVariationSeminorm_eq_ePVariationOn_rpow hr]
  have hle : ENNReal.ofReal ‖a N - a M‖ ^ r ≤ ePVariationOn r a Idx := by
    simpa only [edist_dist, dist_eq_norm] using
      edist_rpow_le_ePVariationOn (p := r) (f := a) hN hM
  calc ENNReal.ofReal ‖a N - a M‖
      = (ENNReal.ofReal ‖a N - a M‖ ^ r) ^ (1 / r) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one]
    _ ≤ ePVariationOn r a Idx ^ (1 / r) :=
        ENNReal.rpow_le_rpow hle (one_div_nonneg.mpr hr.le)

/-- Pointwise maximal domination for sequences: $\sup_{N \in \mathbb{I}} \lvert a_N \rvert \le
\lvert a_{N_0} \rvert + \mathcal{V}^r(a_N : N \in \mathbb{I})$ for $N_0 \in \mathbb{I}$ and
$r > 0$. -/
theorem maximalSupSeminorm_le_add_rVariationSeminorm (Idx : Set ℕ) {r : ℝ} (hr : 0 < r)
    (a : ℕ → ℂ) {N₀ : ℕ} (hN₀ : N₀ ∈ Idx) :
    maximalSupSeminorm Idx a ≤ ENNReal.ofReal ‖a N₀‖ + rVariationSeminorm Idx r a := by
  refine iSup_le fun N ↦ iSup_le fun hN ↦ ?_
  have htri : ‖a N‖ ≤ ‖a N₀‖ + ‖a N - a N₀‖ := by
    simpa only [add_sub_cancel] using norm_add_le (a N₀) (a N - a N₀)
  calc ENNReal.ofReal ‖a N‖
      ≤ ENNReal.ofReal ‖a N₀‖ + ENNReal.ofReal ‖a N - a N₀‖ := by
        rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal htri
    _ ≤ ENNReal.ofReal ‖a N₀‖ + rVariationSeminorm Idx r a :=
        add_le_add_right (ofReal_norm_sub_le_rVariationSeminorm Idx hr a hN hN₀) _

/-- Pointwise maximal domination for function families: $A^*(x) \le \lvert A_{N_0}(x) \rvert +
\mathcal{V}^r(A_N : N \in \mathbb{I})(x)$ for $N_0 \in \mathbb{I}$ and $r > 0$. -/
theorem maximalSupFunctional_le_add_rVariationFunctional {X : Type*} (Idx : Set ℕ) {r : ℝ}
    (hr : 0 < r) (A : ℕ → X → ℂ) {N₀ : ℕ} (hN₀ : N₀ ∈ Idx) (x : X) :
    maximalSupFunctional Idx A x ≤
      ENNReal.ofReal ‖A N₀ x‖ + rVariationFunctional Idx r A x :=
  maximalSupSeminorm_le_add_rVariationSeminorm Idx hr (fun N ↦ A N x) hN₀

/-- Explicit formula $2^{\max(0, 1/p - 1)}$ for the $L^p$ quasi-triangle constant at $p > 0$. -/
theorem lpAddConst_ofReal_eq {p : ℝ} (hp : 0 < p) :
    (ENNReal.ofReal p).LpAddConst = ENNReal.ofReal ((2 : ℝ) ^ max (0 : ℝ) (1 / p - 1)) := by
  unfold ENNReal.LpAddConst
  split_ifs with hmem
  · have hmax : max (0 : ℝ) (1 / p - 1) = 1 / p - 1 :=
      max_eq_right (by linarith [one_lt_one_div hp (ENNReal.ofReal_lt_one.mp hmem.2)])
    rw [ENNReal.toReal_ofReal hp.le, hmax, ← ENNReal.ofReal_rpow_of_pos (by positivity),
      show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num]
  · have hp1 : 1 ≤ p := le_of_not_gt fun hlt ↦
      hmem ⟨ENNReal.ofReal_pos.mpr hp, ENNReal.ofReal_lt_one.mpr hlt⟩
    rw [max_eq_left (by linarith [div_le_one_of_le₀ hp1 hp.le]),
      Real.rpow_zero, ENNReal.ofReal_one]

/-- Quasi-triangle $L^p(\mu)$ maximal bound ($0 < p < \infty$, $r \ge 1$). -/
theorem eLpNorm_maximalSupFunctional_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (Idx : Set ℕ) {p r : ℝ} (hp : 0 < p) (hr : 1 ≤ r) {A : ℕ → X → ℂ}
    (hA : ∀ N ∈ Idx, Measurable (A N)) {N₀ : ℕ} (hN₀ : N₀ ∈ Idx) :
    eLpNorm (maximalSupFunctional Idx A) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((2 : ℝ) ^ max (0 : ℝ) (1 / p - 1)) *
        (eLpNorm (A N₀) (ENNReal.ofReal p) μ +
          eLpNorm (rVariationFunctional Idx r A) (ENNReal.ofReal p) μ) := by
  have heq_norm : eLpNorm (fun x ↦ ENNReal.ofReal ‖A N₀ x‖) (ENNReal.ofReal p) μ =
      eLpNorm (A N₀) (ENNReal.ofReal p) μ :=
    le_antisymm
      (eLpNorm_mono_eNorm (hA N₀ hN₀).norm.ennreal_ofReal.aestronglyMeasurable
        fun _ ↦ by simp)
      (eLpNorm_mono_eNorm (hA N₀ hN₀).aestronglyMeasurable fun _ ↦ by simp)
  calc eLpNorm (maximalSupFunctional Idx A) (ENNReal.ofReal p) μ
      ≤ eLpNorm ((fun x ↦ ENNReal.ofReal ‖A N₀ x‖) + rVariationFunctional Idx r A)
          (ENNReal.ofReal p) μ :=
        eLpNorm_mono_eNorm (measurable_maximalSupFunctional Idx hA).aestronglyMeasurable
          fun x ↦ by
            simpa using maximalSupFunctional_le_add_rVariationFunctional Idx (by linarith) A hN₀ x
    _ ≤ (ENNReal.ofReal p).LpAddConst *
          (eLpNorm (fun x ↦ ENNReal.ofReal ‖A N₀ x‖) (ENNReal.ofReal p) μ +
            eLpNorm (rVariationFunctional Idx r A) (ENNReal.ofReal p) μ) :=
        eLpNorm_add_le' (ENNReal.ofReal p)
    _ = ENNReal.ofReal ((2 : ℝ) ^ max (0 : ℝ) (1 / p - 1)) *
          (eLpNorm (A N₀) (ENNReal.ofReal p) μ +
            eLpNorm (rVariationFunctional Idx r A) (ENNReal.ofReal p) μ) := by
        rw [lpAddConst_ofReal_eq hp, heq_norm]

/-- Operator-norm $L^p(\mu)$ maximal inequality ($0 < p < \infty$, $r \ge 1$) for families
$(T_N)_{N \ge 1}$ on a seminormed space. -/
theorem eLpNorm_maximalSupFunctional_operator_le {X E : Type*} [MeasurableSpace X]
    [SeminormedAddCommGroup E] (μ : Measure X) {p r C₀ C₁ : ℝ} (hp : 0 < p) (hr : 1 ≤ r)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (T : ℕ → E → X → ℂ) (v : E)
    (hmeas : ∀ N, 1 ≤ N → Measurable (T N v))
    (hT₁ : eLpNorm (T 1 v) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C₀ * ‖v‖))
    (hVar : eLpNorm (rVariationFunctional {N : ℕ | 1 ≤ N} r (fun N ↦ T N v))
      (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C₁ * ‖v‖)) :
    eLpNorm (maximalSupFunctional {N : ℕ | 1 ≤ N} (fun N ↦ T N v)) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((2 : ℝ) ^ max (0 : ℝ) (1 / p - 1) * (C₀ + C₁) * ‖v‖) := by
  calc eLpNorm (maximalSupFunctional {N : ℕ | 1 ≤ N} (fun N ↦ T N v)) (ENNReal.ofReal p) μ
      ≤ ENNReal.ofReal ((2 : ℝ) ^ max (0 : ℝ) (1 / p - 1)) *
          (eLpNorm (T 1 v) (ENNReal.ofReal p) μ +
            eLpNorm (rVariationFunctional {N : ℕ | 1 ≤ N} r (fun N ↦ T N v))
              (ENNReal.ofReal p) μ) :=
        eLpNorm_maximalSupFunctional_le μ {N : ℕ | 1 ≤ N} hp hr hmeas (by simp)
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ max (0 : ℝ) (1 / p - 1)) *
          (ENNReal.ofReal (C₀ * ‖v‖) + ENNReal.ofReal (C₁ * ‖v‖)) := by gcongr
    _ = ENNReal.ofReal ((2 : ℝ) ^ max (0 : ℝ) (1 / p - 1) * (C₀ + C₁) * ‖v‖) := by
        rw [← ENNReal.ofReal_add (mul_nonneg hC₀ (norm_nonneg v))
          (mul_nonneg hC₁ (norm_nonneg v)), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

private lemma strictMono_snoc_of_lt {n : ℕ} {u : Fin (n + 1) → ℕ} (hu : StrictMono u)
    {x : ℕ} (hx : u (Fin.last n) < x) : StrictMono (Fin.snoc u x) := by
  intro i j
  refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> intro hij
  · exact absurd hij (lt_irrefl _)
  · rw [Fin.snoc_castSucc, Fin.snoc_last]; exact (hu.monotone (Fin.le_last i')).trans_lt hx
  · exact absurd hij (not_lt_of_ge (Fin.le_last _))
  · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hu (Fin.castSucc_lt_castSucc_iff.mp hij)

private lemma forall_mem_snoc {n : ℕ} {Idx : Set ℕ} {u : Fin n → ℕ}
    (hu : ∀ k, u k ∈ Idx) {x : ℕ} (hx : x ∈ Idx) (k : Fin (n + 1)) :
    (Fin.snoc u x : Fin (n + 1) → ℕ) k ∈ Idx :=
  Fin.lastCases (by simpa using hx) (fun i ↦ by simpa using hu i) k

private lemma sum_rpow_snoc {K : ℕ} (a : ℕ → ℂ) (r : ℝ) (u : Fin (K + 1) → ℕ)
    (x : ℕ) :
    (∑ k : Fin (K + 1), ENNReal.ofReal ‖a ((Fin.snoc u x : Fin (K + 2) → ℕ) k.succ) -
        a ((Fin.snoc u x : Fin (K + 2) → ℕ) k.castSucc)‖ ^ r) =
      (∑ k : Fin K, ENNReal.ofReal ‖a (u k.succ) - a (u k.castSucc)‖ ^ r) +
        ENNReal.ofReal ‖a x - a (u (Fin.last K))‖ ^ r := by
  rw [Fin.sum_univ_castSucc]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun _ _ ↦ by
      rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc])
    (by rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc])

private lemma jumpChain_rpow_le_rVariationSeminorm_rpow (Idx : Set ℕ) {r lam : ℝ}
    (hr : 0 < r) (hlam : 0 < lam) (a : ℕ → ℂ) {J : ℕ} (hJ : 1 ≤ J) {s t : Fin J → ℕ}
    (hc : IsJumpChain Idx lam a J s t) :
    ENNReal.ofReal (lam ^ r) * (J : ℝ≥0∞) ≤ rVariationSeminorm Idx r a ^ r := by
  have hind : ∀ (m : ℕ) (hm : m ≤ J), ∃ (K : ℕ) (u : Fin (K + 1) → ℕ), m ≤ K ∧
      StrictMono u ∧ (∀ k, u k ∈ Idx) ∧
      (∀ hm0 : 0 < m, u (Fin.last K) = t ⟨m - 1, by omega⟩) ∧
      (m = 0 → u (Fin.last K) = s ⟨0, hJ⟩) ∧
      ENNReal.ofReal (lam ^ r) * (m : ℝ≥0∞) ≤
        ∑ k : Fin K, ENNReal.ofReal ‖a (u k.succ) - a (u k.castSucc)‖ ^ r := by
    intro m; induction m with
    | zero =>
      exact fun _ ↦ ⟨0, ![s ⟨0, hJ⟩], le_rfl, fun _ _ _ ↦ by omega,
        fun k ↦ by fin_cases k; exact (hc.1 ⟨0, hJ⟩).1, fun h ↦ (lt_irrefl 0 h).elim,
        fun _ ↦ rfl, by simp⟩
    | succ m ih =>
      intro hmJ
      obtain ⟨K, u, hmK, hu_mono, hu_mem, hu_pos, hu_zero, hu_sum⟩ := ih (Nat.le_of_succ_le hmJ)
      have hlast_le : u (Fin.last K) ≤ s ⟨m, hmJ⟩ := by
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · exact (hu_zero rfl).le
        · rw [hu_pos hm0]
          exact hc.2.2.1 ⟨m - 1, by omega⟩ ⟨m, hmJ⟩
            (Fin.mk_lt_mk.mpr (Nat.sub_lt hm0 zero_lt_one))
      have hterm : ENNReal.ofReal (lam ^ r) ≤
          ENNReal.ofReal ‖a (t ⟨m, hmJ⟩) - a (s ⟨m, hmJ⟩)‖ ^ r := by
        rw [← ENNReal.ofReal_rpow_of_pos hlam]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hc.2.2.2 ⟨m, hmJ⟩).le) hr.le
      rcases lt_or_eq_of_le hlast_le with hlt | heq
      · let u₁ : Fin (K + 2) → ℕ := Fin.snoc u (s ⟨m, hmJ⟩)
        let u₂ : Fin (K + 3) → ℕ := Fin.snoc u₁ (t ⟨m, hmJ⟩)
        refine ⟨K + 2, u₂, by omega,
          strictMono_snoc_of_lt (strictMono_snoc_of_lt hu_mono hlt)
            (by simpa [u₁] using hc.2.1 ⟨m, hmJ⟩),
          forall_mem_snoc (forall_mem_snoc hu_mem (hc.1 ⟨m, hmJ⟩).1) (hc.1 ⟨m, hmJ⟩).2,
          fun _ ↦ by simp [u₂], fun _ ↦ by omega, ?_⟩
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one,
          sum_rpow_snoc a r u₁ (t ⟨m, hmJ⟩), sum_rpow_snoc a r u (s ⟨m, hmJ⟩),
          show u₁ (Fin.last (K + 1)) = s ⟨m, hmJ⟩ by simp [u₁], add_assoc]
        exact add_le_add hu_sum (le_add_of_le_right hterm)
      · let u₁ : Fin (K + 2) → ℕ := Fin.snoc u (t ⟨m, hmJ⟩)
        refine ⟨K + 1, u₁, by omega,
          strictMono_snoc_of_lt hu_mono (heq.trans_lt (hc.2.1 ⟨m, hmJ⟩)),
          forall_mem_snoc hu_mem (hc.1 ⟨m, hmJ⟩).2,
          fun _ ↦ by simp [u₁], fun _ ↦ by omega, ?_⟩
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, sum_rpow_snoc a r u (t ⟨m, hmJ⟩), heq]
        exact add_le_add hu_sum hterm
  obtain ⟨K, u, hJK, hu_mono, hu_mem, _, _, hu_sum⟩ := hind J le_rfl
  exact hu_sum.trans
    (sum_rpow_le_rVariationSeminorm_rpow Idx hr a (hJ.trans hJK) hu_mono hu_mem)

/-- Pointwise $\lambda$-jump domination by $r$-variation for sequences ($r > 0$, $\lambda > 0$):
$\lambda^r N_\lambda(a_N : N \in \mathbb{I}) \le \mathcal{V}^r(a_N : N \in \mathbb{I})^r$. -/
theorem rpow_mul_jumpCountingFunction_le_rVariationSeminorm_rpow (Idx : Set ℕ) {r lam : ℝ}
    (hr : 0 < r) (hlam : 0 < lam) (a : ℕ → ℂ) :
    ENNReal.ofReal (lam ^ r) * (jumpCountingFunction Idx lam a).toENNReal ≤
      rVariationSeminorm Idx r a ^ r := by
  rcases eq_top_or_lt_top (jumpCountingFunction Idx lam a) with htop | hlt
  · rw [htop, ENat.toENNReal_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    by_contra hfin_not
    have hfin : rVariationSeminorm Idx r a ^ r ≠ ⊤ := fun heq ↦ hfin_not (heq ▸ le_rfl)
    let c : ℝ≥0 := ⟨lam ^ r, by positivity⟩
    obtain ⟨M, hM⟩ := Archimedean.arch (rVariationSeminorm Idx r a ^ r).toNNReal
      (Subtype.mk_lt_mk.mpr (by positivity) : (0 : ℝ≥0) < c)
    have hlt_top : ((M : ℕ) : ℕ∞) < jumpCountingFunction Idx lam a :=
      htop ▸ ENat.natCast_lt_top M
    rw [jumpCountingFunction_def] at hlt_top; simp only [lt_iSup_iff] at hlt_top
    obtain ⟨J, hJ1, s, t, hc, hMJ⟩ := hlt_top
    have hJM : M + 1 ≤ J := Nat.lt_iff_add_one_le.mp (Nat.cast_lt.mp hMJ)
    have h2 : ENNReal.ofReal (lam ^ r) * ((M + 1 : ℕ) : ℝ≥0∞) ≤
        rVariationSeminorm Idx r a ^ r :=
      (by gcongr : ENNReal.ofReal (lam ^ r) * ((M + 1 : ℕ) : ℝ≥0∞) ≤
        ENNReal.ofReal (lam ^ r) * (J : ℝ≥0∞)).trans
          (jumpChain_rpow_le_rVariationSeminorm_rpow Idx hr hlam a hJ1 hc)
    have h3 : rVariationSeminorm Idx r a ^ r <
        ENNReal.ofReal (lam ^ r) * ((M + 1 : ℕ) : ℝ≥0∞) := by
      rw [← ENNReal.coe_toNNReal hfin,
        show ENNReal.ofReal (lam ^ r) = (c : ℝ≥0∞) by
          rw [ENNReal.ofReal, Real.toNNReal_of_nonneg (by positivity : 0 ≤ lam ^ r)]; rfl,
        mul_comm, ← ENNReal.coe_natCast, ← ENNReal.coe_mul, ENNReal.coe_lt_coe]
      calc (rVariationSeminorm Idx r a ^ r).toNNReal ≤ M • c := hM
        _ < ((M + 1 : ℕ) : ℝ≥0) * c := by
            rw [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, add_one_mul]
            exact lt_add_of_pos_right _ (Subtype.mk_lt_mk.mpr (by positivity))
    exact (not_le_of_gt h3) h2
  · obtain ⟨J₀, hJ₀⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    rw [← hJ₀, ENat.toENNReal_coe]
    rcases Nat.eq_zero_or_pos J₀ with rfl | hJ₀_pos
    · simp
    · have hlt_sup : ((J₀ - 1 : ℕ) : ℕ∞) < jumpCountingFunction Idx lam a := by
        rw [← hJ₀, Nat.cast_lt]; exact Nat.sub_lt hJ₀_pos zero_lt_one
      rw [jumpCountingFunction_def] at hlt_sup; simp only [lt_iSup_iff] at hlt_sup
      obtain ⟨J, hJ1, s, t, hc, hJlt⟩ := hlt_sup
      have hJ₀J : J₀ ≤ J := by have := Nat.cast_lt.mp hJlt; omega
      exact (by gcongr : ENNReal.ofReal (lam ^ r) * (J₀ : ℝ≥0∞) ≤
        ENNReal.ofReal (lam ^ r) * (J : ℝ≥0∞)).trans
          (jumpChain_rpow_le_rVariationSeminorm_rpow Idx hr hlam a hJ1 hc)

/-- Pointwise $\lambda$-jump domination by $r$-variation for function families ($r > 0$,
$\lambda > 0$). -/
theorem rpow_mul_jumpCountingFunctional_le_rVariationFunctional_rpow {X : Type*} (Idx : Set ℕ)
    {r lam : ℝ} (hr : 0 < r) (hlam : 0 < lam) (A : ℕ → X → ℂ) (x : X) :
    ENNReal.ofReal (lam ^ r) * (jumpCountingFunctional Idx lam A x).toENNReal ≤
      rVariationFunctional Idx r A x ^ r :=
  rpow_mul_jumpCountingFunction_le_rVariationSeminorm_rpow Idx hr hlam (fun N ↦ A N x)

end MaximalAndJumpDomination

/-! ### 4. Quantitative Rate Criterion, $2$-Periodic Cesàro Bounds, and Harmonic Divergence -/

section QuantitativeCriteria

private lemma sum_inv_sq_le_two (K : ℕ) :
    ∑ j : Fin K, (1 / ((j : ℕ) + 1 : ℝ)) ^ 2 ≤ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ (1 / ((m : ℝ) + 1)) ^ 2)]
  have htel : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), (1 / ((i : ℝ) + 1)) ^ 2 ≤
      2 - 1 / ((n : ℝ) + 1) := fun n ↦ by
    induction n with
    | zero => norm_num
    | succ n ihn =>
      rw [Finset.sum_range_succ]
      have hstep : (1 / (((n + 1 : ℕ) : ℝ) + 1)) ^ 2 ≤
          1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
        rw [div_sub_div _ _ (by positivity) (by positivity), sq, div_mul_div_comm, one_mul]
        push_cast; gcongr <;> linarith
      linarith
  rcases K with _ | m
  · simp
  · linarith [htel m, show (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) by positivity]

private lemma nat_add_one_le_of_strictMono {n : ℕ} {s : Fin n → ℕ} (hs : StrictMono s)
    (h1 : ∀ j, 1 ≤ s j) (j : Fin n) : (j : ℕ) + 1 ≤ s j := by
  obtain ⟨val, hlt⟩ := j
  induction val with
  | zero => simpa using h1 ⟨0, hlt⟩
  | succ k ih =>
    have hprev : k + 1 ≤ s ⟨k, Nat.lt_of_succ_lt hlt⟩ := ih (Nat.lt_of_succ_lt hlt)
    have hlt_s : s ⟨k, Nat.lt_of_succ_lt hlt⟩ < s ⟨k + 1, hlt⟩ :=
      hs (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    dsimp; omega

/-- Any sequence $(a_N)_{N \ge 1}$ converging to $L$ at rate $\lVert a_N - L\rVert \le B / N$
has $r$-variation bounded by $4 B$ for every $r \ge 2$. -/
theorem rVariationSeminorm_le_of_norm_sub_le_div {r B : ℝ} (hr : 2 ≤ r) (hB : 0 ≤ B)
    {a : ℕ → ℂ} {L : ℂ} (ha : ∀ N, 1 ≤ N → ‖a N - L‖ ≤ B / N) :
    rVariationSeminorm {N : ℕ | 1 ≤ N} r a ≤ ENNReal.ofReal (4 * B) := by
  have hr0 : 0 < r := by linarith
  refine iSup_le fun K ↦ iSup_le fun _ ↦ iSup_le fun s ↦ iSup_le fun hs ↦
    iSup_le fun hs1 ↦ ?_
  have hsum : ∑ j : Fin K, ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ r ≤
      ENNReal.ofReal ((4 * B) ^ r) := by
    calc ∑ j : Fin K, ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ r
        ≤ ∑ j : Fin K, ENNReal.ofReal ((2 * B) ^ r * (1 / ((j : ℕ) + 1 : ℝ)) ^ 2) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hj_le : (j : ℕ) + 1 ≤ s j.castSucc :=
            nat_add_one_le_of_strictMono hs hs1 j.castSucc
          have hj_lt : s j.castSucc < s j.succ := hs j.castSucc_lt_succ
          have hdiff : ‖a (s j.succ) - a (s j.castSucc)‖ ≤
              2 * B * (1 / ((j : ℕ) + 1 : ℝ)) := by
            calc ‖a (s j.succ) - a (s j.castSucc)‖
                = ‖(a (s j.succ) - L) - (a (s j.castSucc) - L)‖ := by ring_nf
              _ ≤ ‖a (s j.succ) - L‖ + ‖a (s j.castSucc) - L‖ := norm_sub_le _ _
              _ ≤ B / (s j.succ : ℝ) + B / (s j.castSucc : ℝ) :=
                  add_le_add (ha _ (hs1 _)) (ha _ (hs1 _))
              _ ≤ B / ((j : ℕ) + 1 : ℝ) + B / ((j : ℕ) + 1 : ℝ) := by
                  gcongr <;> exact_mod_cast (by omega)
              _ = 2 * B * (1 / ((j : ℕ) + 1 : ℝ)) := by ring
          have hinv0 : (0 : ℝ) < 1 / ((j : ℕ) + 1 : ℝ) := by positivity
          rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le]
          refine ENNReal.ofReal_le_ofReal ?_
          calc ‖a (s j.succ) - a (s j.castSucc)‖ ^ r
              ≤ (2 * B * (1 / ((j : ℕ) + 1 : ℝ))) ^ r :=
                Real.rpow_le_rpow (norm_nonneg _) hdiff hr0.le
            _ = (2 * B) ^ r * (1 / ((j : ℕ) + 1 : ℝ)) ^ r :=
                Real.mul_rpow (by positivity) hinv0.le
            _ ≤ (2 * B) ^ r * (1 / ((j : ℕ) + 1 : ℝ)) ^ (2 : ℝ) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_ge hinv0
                    (div_le_one_of_le₀ (by linarith) (by positivity)) hr) (by positivity)
            _ = (2 * B) ^ r * (1 / ((j : ℕ) + 1 : ℝ)) ^ 2 := by rw [Real.rpow_two]
      _ = ENNReal.ofReal ((2 * B) ^ r * ∑ j : Fin K, (1 / ((j : ℕ) + 1 : ℝ)) ^ 2) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), ← Finset.mul_sum]
      _ ≤ ENNReal.ofReal ((2 * B) ^ r * 2) :=
          ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (sum_inv_sq_le_two K) (by positivity))
      _ ≤ ENNReal.ofReal ((4 * B) ^ r) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h2r : (2 : ℝ) ≤ 2 ^ r := by
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
              (by norm_num : (1 : ℝ) ≤ 2) (by linarith : 1 ≤ r)
          calc (2 * B) ^ r * 2 ≤ (2 * B) ^ r * 2 ^ r :=
                mul_le_mul_of_nonneg_left h2r (by positivity)
            _ = (4 * B) ^ r := by rw [← Real.mul_rpow (by positivity) (by norm_num)]; ring_nf
  calc (∑ j : Fin K, ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ r) ^ (1 / r)
      ≤ ENNReal.ofReal ((4 * B) ^ r) ^ (1 / r) := ENNReal.rpow_le_rpow hsum (by positivity)
    _ = ENNReal.ofReal (4 * B) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity), mul_one_div_cancel hr0.ne', Real.rpow_one]

/-- Quantitative $O(1/N)$ Cesàro convergence rate for $2$-periodic complex sequences on
$n \ge 1$. -/
theorem cesaro_two_periodic_norm_sub_le {u : ℕ → ℂ}
    (hper : ∀ n, 1 ≤ n → u (n + 2) = u n) {N : ℕ} (hN : 1 ≤ N) :
    ‖((N : ℂ))⁻¹ * (∑ n ∈ Finset.Icc 1 N, u n) - (u 1 + u 2) / 2‖ ≤
      max ‖u 1‖ ‖u 2‖ / N := by
  have hu_mod : ∀ k : ℕ, u (k + 1) = if k % 2 = 0 then u 1 else u 2 := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | m
      · simp
      · simp
      · rw [hper (m + 1) (by omega), ih m (by omega), show (m + 2) % 2 = m % 2 by omega]
  have hsum : ∀ M : ℕ, ∑ n ∈ Finset.Icc 1 M, u n =
      (M : ℂ) * ((u 1 + u 2) / 2) + if M % 2 = 0 then 0 else (u 1 - u 2) / 2 := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), ih, hu_mod M]
      rcases Nat.mod_two_eq_zero_or_one M with hM0 | hM1
      · simp only [hM0, show (M + 1) % 2 = 1 by omega, ↓reduceIte, one_ne_zero]; push_cast; ring
      · simp only [hM1, show (M + 1) % 2 = 0 by omega, one_ne_zero, ↓reduceIte]; push_cast; ring
  rw [hsum N, mul_add, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega)),
    add_sub_cancel_left]
  split_ifs
  · simp only [mul_zero, norm_zero]; positivity
  · rw [norm_mul, norm_inv, Complex.norm_natCast, div_eq_mul_inv (max _ _),
      mul_comm (N : ℝ)⁻¹]
    gcongr
    calc ‖(u 1 - u 2) / 2‖ = ‖u 1 - u 2‖ / 2 := by simp
      _ ≤ (‖u 1‖ + ‖u 2‖) / 2 := by gcongr; exact norm_sub_le _ _
      _ ≤ (max ‖u 1‖ ‖u 2‖ + max ‖u 1‖ ‖u 2‖) / 2 :=
            div_le_div_of_nonneg_right (add_le_add (le_max_left _ _) (le_max_right _ _))
              (by positivity)
      _ = max ‖u 1‖ ‖u 2‖ := by ring

/-- If a real sequence $u : \mathbb{N} \to \mathbb{R}$ takes value $a$ on even indices and $b$ on
odd indices and its Cesàro averages converge to $L$, then $L = (a + b) / 2$. -/
theorem cesaro_two_periodic_limit {u : ℕ → ℝ} {a b L : ℝ} (h0 : ∀ m, u (2 * m) = a)
    (h1 : ∀ m, u (2 * m + 1) = b)
    (htend : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, u n)
      atTop (𝓝 L)) :
    L = (a + b) / 2 := by
  have hsum : ∀ m : ℕ, ∑ n ∈ Finset.range (2 * m), u n = (m : ℝ) * (a + b) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, h0 m, h1 m]
      push_cast; ring
  have hsub : Tendsto (fun m : ℕ ↦ ((2 * (m + 1) : ℕ) : ℝ)⁻¹ *
      ∑ n ∈ Finset.range (2 * (m + 1)), u n) atTop (𝓝 L) :=
    htend.comp (tendsto_atTop_mono (fun m : ℕ ↦ by dsimp; omega) tendsto_id)
  refine tendsto_nhds_unique hsub (tendsto_const_nhds.congr fun m ↦ ?_)
  rw [hsum (m + 1)]; push_cast
  have : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- Harmonic-jump divergence of $r$-variation for $0 < r \le 1$: if
$\lVert a_{2k+1} - a_{2k} \rVert \ge c / (2k + 1)$ for all $k \ge 1$ and $c > 0$, then
$\mathcal{V}^r(a_N : N \ge 1) = \infty$. -/
theorem rVariationSeminorm_eq_top_of_harmonic_jumps {r c : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hc : 0 < c) {a : ℕ → ℂ}
    (ha : ∀ k : ℕ, 1 ≤ k → c / (2 * k + 1 : ℝ) ≤ ‖a (2 * k + 1) - a (2 * k)‖) :
    rVariationSeminorm {N : ℕ | 1 ≤ N} r a = ⊤ := by
  suffices hpow : rVariationSeminorm {N : ℕ | 1 ≤ N} r a ^ r = ⊤ by
    by_contra hne
    exact ((ENNReal.rpow_lt_top_iff_of_pos hr0).mpr (lt_top_iff_ne_top.mpr hne)).ne hpow
  have hc3 : 0 < c ^ r / 3 := by positivity
  have hlower : ∀ M : ℕ, 1 ≤ M →
      ENNReal.ofReal ((c ^ r / 3) * ∑ m ∈ Finset.range M, (1 / ((m : ℝ) + 1))) ≤
        rVariationSeminorm {N : ℕ | 1 ≤ N} r a ^ r := fun M hM ↦ by
    let s : Fin (2 * M + 1) → ℕ := fun j ↦ j.1 + 2
    let f : Fin M → Fin (2 * M) := fun m ↦ ⟨2 * m.1, by omega⟩
    have hf_inj : Function.Injective f := fun i j hij ↦
      Fin.ext (by have := congrArg Fin.val hij; dsimp [f] at this; omega)
    calc ENNReal.ofReal ((c ^ r / 3) * ∑ m ∈ Finset.range M, (1 / ((m : ℝ) + 1)))
        = ∑ m ∈ Finset.range M, ENNReal.ofReal ((c ^ r / 3) * (1 / ((m : ℝ) + 1))) := by
          rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
      _ = ∑ m : Fin M, ENNReal.ofReal ((c ^ r / 3) * (1 / ((m : ℕ) + 1 : ℝ))) :=
          (Fin.sum_univ_eq_sum_range _ M).symm
      _ ≤ ∑ m : Fin M, ENNReal.ofReal ‖a (s (f m).succ) - a (s (f m).castSucc)‖ ^ r := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          rw [show s (f m).castSucc = 2 * (m.1 + 1) by dsimp [s, f]; omega,
            show s (f m).succ = 2 * (m.1 + 1) + 1 by dsimp [s, f]; omega,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le]
          refine ENNReal.ofReal_le_ofReal ?_
          have hd_pos : (0 : ℝ) < 1 / (2 * (m.1 + 1 : ℕ) + 1 : ℝ) := by positivity
          have hdiv_le : (1 : ℝ) / 3 * (1 / ((m : ℕ) + 1 : ℝ)) ≤
              1 / (2 * (m.1 + 1 : ℕ) + 1 : ℝ) := by
            rw [one_div_mul_one_div, one_div_le_one_div (by positivity) (by positivity)]
            push_cast; linarith
          calc (c ^ r / 3) * (1 / ((m : ℕ) + 1 : ℝ))
              = c ^ r * ((1 : ℝ) / 3 * (1 / ((m : ℕ) + 1 : ℝ))) := by ring
            _ ≤ c ^ r * (1 / (2 * (m.1 + 1 : ℕ) + 1 : ℝ)) ^ (1 : ℝ) := by
                rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_left hdiv_le (by positivity)
            _ ≤ c ^ r * (1 / (2 * (m.1 + 1 : ℕ) + 1 : ℝ)) ^ r :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_ge hd_pos
                    (div_le_one_of_le₀ (by push_cast; linarith) (by positivity)) hr1)
                  (by positivity)
            _ = (c / (2 * (m.1 + 1 : ℕ) + 1 : ℝ)) ^ r := by
                rw [← Real.mul_rpow hc.le hd_pos.le, mul_one_div]
            _ ≤ ‖a (2 * (m.1 + 1) + 1) - a (2 * (m.1 + 1))‖ ^ r :=
                Real.rpow_le_rpow (by positivity) (ha (m.1 + 1) (by omega)) hr0.le
      _ = ∑ j ∈ Finset.univ.image f, ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ r :=
          (Finset.sum_image (f := fun j : Fin (2 * M) ↦
            ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ r)
            (fun _ _ _ _ h ↦ hf_inj h)).symm
      _ ≤ ∑ j : Fin (2 * M), ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ r :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ rVariationSeminorm {N : ℕ | 1 ≤ N} r a ^ r :=
          sum_rpow_le_rVariationSeminorm_rpow {N : ℕ | 1 ≤ N} hr0 a (K := 2 * M) (by omega)
            (s := s) (fun i j hij ↦ by dsimp [s]; omega) (fun j ↦ by dsimp [s]; omega)
  by_contra hne
  have htend := Filter.Tendsto.const_mul_atTop hc3 Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨M, hMgt, hM1⟩ :=
    ((htend.eventually_gt_atTop (rVariationSeminorm {N : ℕ | 1 ≤ N} r a ^ r).toReal).and
      (eventually_ge_atTop 1)).exists
  have hle := ENNReal.toReal_mono hne (hlower M hM1)
  rw [ENNReal.toReal_ofReal
    (mul_nonneg hc3.le (Finset.sum_nonneg fun _ _ ↦ by positivity))] at hle
  linarith

end QuantitativeCriteria

/-! ### 5. Dense-Subspace-Free Cauchy, $\mu$-a.e., and $L^p(\mu)$ Convergence -/

section VariationalConvergence

private lemma map_subtypeVal_atTop_eq_inf_principal {Idx : Set ℕ} (hIdx : Idx.Infinite) :
    Filter.map (Subtype.val : Idx → ℕ) atTop = atTop ⊓ 𝓟 Idx := by
  ext S; simp only [mem_map, mem_inf_principal]
  have : Nonempty Idx := hIdx.nonempty.to_subtype
  rw [mem_atTop_sets, mem_atTop_sets]
  exact ⟨fun ⟨⟨N₀, _⟩, hS⟩ ↦ ⟨N₀, fun n hn hnIdx ↦ hS ⟨n, hnIdx⟩ hn⟩,
    fun ⟨N, hS⟩ ↦ let ⟨m, hmIdx, hmN⟩ := hIdx.exists_gt N
      ⟨⟨m, hmIdx⟩, fun k hk ↦ hS k.1 (hmN.le.trans hk) k.2⟩⟩

/-- Deterministic Cauchy criterion from finite $r$-variation ($r > 0$) along an infinite index set
$\mathbb{I} \subseteq \mathbb{N}$. -/
theorem cauchySeq_of_rVariationSeminorm_lt_top {Idx : Set ℕ} (hIdx : Idx.Infinite) {r : ℝ}
    (hr : 0 < r) {a : ℕ → ℂ} (hvar : rVariationSeminorm Idx r a < ⊤) :
    CauchySeq (fun n : Idx ↦ a n) := by
  have : Nonempty Idx := hIdx.nonempty.to_subtype
  by_contra hnc
  rw [Metric.cauchySeq_iff] at hnc; push Not at hnc
  obtain ⟨ε, hε, hstep⟩ := hnc
  set lam : ℝ := ε / 2
  have hlam : 0 < lam := half_pos hε
  have hex : ∀ M : ℕ, ∃ u ∈ Idx, ∃ v ∈ Idx,
      M ≤ u ∧ u < v ∧ lam < ‖a v - a u‖ := fun M ↦ by
    obtain ⟨m₀, hm₀Idx, hm₀M⟩ := hIdx.exists_gt M
    obtain ⟨m, hm, n, hn, hdist⟩ := hstep ⟨m₀, hm₀Idx⟩
    rw [Complex.dist_eq] at hdist
    have hlt_dist : lam < ‖a m.1 - a n.1‖ := (half_lt_self hε).trans_le hdist
    rcases lt_trichotomy m.1 n.1 with hmn | heq | hnm
    · exact ⟨m.1, m.2, n.1, n.2, hm₀M.le.trans hm, hmn, by rwa [norm_sub_rev]⟩
    · exfalso; rw [heq, sub_self, norm_zero] at hdist; linarith
    · exact ⟨n.1, n.2, m.1, m.2, hm₀M.le.trans hn, hnm, hlt_dist⟩
  classical
  let nextU : ℕ → ℕ := fun M ↦ Classical.choose (hex M)
  let nextV : ℕ → ℕ := fun M ↦ Classical.choose (Classical.choose_spec (hex M)).2
  have hspec : ∀ M : ℕ, nextU M ∈ Idx ∧ nextV M ∈ Idx ∧ M ≤ nextU M ∧
      nextU M < nextV M ∧ lam < ‖a (nextV M) - a (nextU M)‖ := fun M ↦
    let h1 := Classical.choose_spec (hex M); let h2 := Classical.choose_spec h1.2
    ⟨h1.1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2⟩
  let thresh : ℕ → ℕ := fun k ↦ Nat.rec 0 (fun _ prev ↦ nextV prev) k
  have htop : jumpCountingFunction Idx lam a = ⊤ := by
    by_contra hne
    obtain ⟨J₀, hJ₀⟩ := ENat.ne_top_iff_exists.mp hne
    have hth_mono : Monotone thresh := monotone_nat_of_le_succ fun k ↦
      (hspec (thresh k)).2.2.1.trans (hspec (thresh k)).2.2.2.1.le
    have hc : IsJumpChain Idx lam a (J₀ + 1) (fun j ↦ nextU (thresh j.1))
        (fun j ↦ nextV (thresh j.1)) :=
      ⟨fun _ ↦ ⟨(hspec _).1, (hspec _).2.1⟩, fun _ ↦ (hspec _).2.2.2.1,
        fun i j hij ↦ (hth_mono (Nat.succ_le_of_lt hij)).trans (hspec (thresh j.1)).2.2.1,
        fun _ ↦ (hspec _).2.2.2.2⟩
    have hle : ((J₀ + 1 : ℕ) : ℕ∞) ≤ jumpCountingFunction Idx lam a :=
      le_iSup_of_le (J₀ + 1) <| le_iSup_of_le (Nat.le_add_left 1 J₀) <|
        le_iSup_of_le _ <| le_iSup_of_le _ <| le_iSup_of_le hc le_rfl
    rw [← hJ₀, Nat.cast_le] at hle; omega
  have hdom := rpow_mul_jumpCountingFunction_le_rVariationSeminorm_rpow Idx hr hlam a
  rw [htop, ENat.toENNReal_top,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne', top_le_iff] at hdom
  exact ((ENNReal.rpow_lt_top_iff_of_pos hr).mpr hvar).ne hdom

/-- Deterministic convergence from finite $r$-variation ($r > 0$) along an infinite index set
$\mathbb{I} \subseteq \mathbb{N}$. -/
theorem exists_tendsto_of_rVariationSeminorm_lt_top {Idx : Set ℕ} (hIdx : Idx.Infinite)
    {r : ℝ} (hr : 0 < r) {a : ℕ → ℂ} (hvar : rVariationSeminorm Idx r a < ⊤) :
    ∃ z : ℂ, Tendsto a (atTop ⊓ 𝓟 Idx) (𝓝 z) := by
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_rVariationSeminorm_lt_top hIdx hr hvar)
  exact ⟨z, by rwa [← map_subtypeVal_atTop_eq_inf_principal hIdx, tendsto_map'_iff]⟩

/-- Almost-everywhere finiteness of $r$-variation ($0 < p < \infty$, $0 \le r$) from a finite
$L^p(\mu)$ $r$-variation bound. -/
theorem ae_rVariationSeminorm_lt_top_of_eLpNorm_lt_top {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (Idx : Set ℕ) {p r : ℝ} (hp : 0 < p) {F : ℕ → X → ℂ}
    (hF : ∀ N ∈ Idx, Measurable (F N))
    (hvar : eLpNorm (rVariationFunctional Idx r F) (ENNReal.ofReal p) μ < ⊤) :
    ∀ᵐ x ∂μ, rVariationSeminorm Idx r (fun N ↦ F N x) < ⊤ := by
  have hg := measurable_rVariationFunctional Idx r hF
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hp)] at hvar
  have hae : ∀ᵐ x ∂μ, rVariationFunctional Idx r F x ^ p < ⊤ :=
    ae_lt_top ((ENNReal.monotone_rpow_of_nonneg hp.le).measurable.comp hg) (by simpa using hvar.ne)
  exact hae.mono fun _ hx ↦ (ENNReal.rpow_lt_top_iff_of_pos hp).mp hx

/-- Dense-subspace-free $\mu$-almost everywhere and $L^p(\mu)$ convergence ($0 < p < \infty$,
$1 \le r$) from finite $L^p(\mu)$ norm at a base index $N_0 \in \mathbb{I}$ and finite $L^p(\mu)$
$r$-variation along an infinite index set $\mathbb{I} \subseteq \mathbb{N}$. -/
theorem exists_tendsto_ae_and_eLpNorm_of_rVariation {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {Idx : Set ℕ} (hIdx : Idx.Infinite) {p r : ℝ} (hp : 0 < p) (hr : 1 ≤ r)
    {F : ℕ → X → ℂ} (hF : ∀ N ∈ Idx, Measurable (F N))
    {N₀ : ℕ} (hN₀ : N₀ ∈ Idx) (hFN₀ : MemLp (F N₀) (ENNReal.ofReal p) μ)
    (hvar : eLpNorm (rVariationFunctional Idx r F) (ENNReal.ofReal p) μ < ⊤) :
    ∃ g : X → ℂ, MemLp g (ENNReal.ofReal p) μ ∧
      (∀ᵐ x ∂μ, Tendsto (fun N ↦ F N x) (atTop ⊓ 𝓟 Idx) (𝓝 (g x))) ∧
      Tendsto (fun N ↦ eLpNorm (fun x ↦ F N x - g x) (ENNReal.ofReal p) μ)
        (atTop ⊓ 𝓟 Idx) (𝓝 0) := by
  have hr0 : 0 < r := by linarith
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have h1p : 0 < 1 / p := one_div_pos.mpr hp
  have : Nonempty Idx := hIdx.nonempty.to_subtype
  have hneBot : (atTop ⊓ 𝓟 Idx).NeBot := by
    rw [← map_subtypeVal_atTop_eq_inf_principal hIdx]; exact Filter.map_neBot
  have hmax_meas := measurable_maximalSupFunctional Idx hF
  have hmax_lt : eLpNorm (maximalSupFunctional Idx F) (ENNReal.ofReal p) μ < ⊤ :=
    (eLpNorm_maximalSupFunctional_le μ Idx hp hr hF hN₀).trans_lt <|
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.add_lt_top.mpr ⟨hFN₀.eLpNorm_lt_top, hvar⟩)
  have hae_var := ae_rVariationSeminorm_lt_top_of_eLpNorm_lt_top μ Idx hp hF hvar
  classical
  let rawLim : X → ℂ := fun x ↦
    if h : rVariationSeminorm Idx r (fun N ↦ F N x) < ⊤ then
      Classical.choose (exists_tendsto_of_rVariationSeminorm_lt_top hIdx hr0 h)
    else 0
  have hraw_ae : ∀ᵐ x ∂μ,
      Tendsto (fun N ↦ F N x) (atTop ⊓ 𝓟 Idx) (𝓝 (rawLim x)) := by
    filter_upwards [hae_var] with x hx
    rw [show rawLim x = Classical.choose
      (exists_tendsto_of_rVariationSeminorm_lt_top hIdx hr0 hx) from dite_eq_left hx]
    exact Classical.choose_spec (exists_tendsto_of_rVariationSeminorm_lt_top hIdx hr0 hx)
  have haesm : AEStronglyMeasurable rawLim μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun i : Idx ↦ (hF i.1 i.2).aestronglyMeasurable) <|
      hraw_ae.mono fun x hx ↦ tendsto_map'_iff.mp <| by
        rwa [map_subtypeVal_atTop_eq_inf_principal hIdx]
  let g : X → ℂ := haesm.mk rawLim
  have hg_meas : Measurable g := haesm.stronglyMeasurable_mk.measurable
  have hg_ae : ∀ᵐ x ∂μ, Tendsto (fun N ↦ F N x) (atTop ⊓ 𝓟 Idx) (𝓝 (g x)) := by
    filter_upwards [hraw_ae, haesm.ae_eq_mk] with x hx heq; dsimp only [g]; rwa [← heq]
  have hg_le : ∀ᵐ x ∂μ, ‖g x‖ₑ ≤ maximalSupFunctional Idx F x := by
    filter_upwards [hg_ae] with x hx
    refine le_of_tendsto ((continuous_eNorm.tendsto (g x)).comp hx) ?_
    rw [eventually_inf_principal]
    exact Eventually.of_forall fun N hN ↦ by
      dsimp only [Function.comp_apply]
      rw [← ofReal_norm, maximalSupFunctional_apply, maximalSupSeminorm_def]
      exact le_iSup_of_le N (le_iSup_of_le hN le_rfl)
  have hg_memLp : MemLp g (ENNReal.ofReal p) μ :=
    memLp_iff.mpr ((eLpNorm_mono_eNorm_ae hg_meas.aestronglyMeasurable
      (by simpa using hg_le)).trans_lt hmax_lt)
  have hmax_lint : ∫⁻ x, maximalSupFunctional Idx F x ^ p ∂μ < ⊤ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
      hmax_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le,
      ENNReal.rpow_lt_top_iff_of_pos h1p] at hmax_lt
    simpa using hmax_lt
  have hmp : Measurable (fun x ↦ maximalSupFunctional Idx F x ^ p) :=
    (ENNReal.monotone_rpow_of_nonneg hp.le).measurable.comp hmax_meas
  have hbound_fin :
      ∫⁻ x, (2 : ℝ≥0∞) ^ p * maximalSupFunctional Idx F x ^ p ∂μ ≠ ⊤ := by
    rw [lintegral_const_mul _ hmp]
    exact (ENNReal.mul_lt_top ((ENNReal.rpow_lt_top_iff_of_pos hp).mpr (by simp)) hmax_lint).ne
  have hF_meas : ∀ᶠ N in atTop ⊓ 𝓟 Idx, Measurable (fun x ↦ ‖F N x - g x‖ₑ ^ p) :=
    eventually_inf_principal.mpr <| Eventually.of_forall fun N hN ↦
      (ENNReal.monotone_rpow_of_nonneg hp.le).measurable.comp ((hF N hN).sub hg_meas).eNorm
  have hF_dom : ∀ᶠ N in atTop ⊓ 𝓟 Idx, ∀ᵐ x ∂μ,
      ‖F N x - g x‖ₑ ^ p ≤ (2 : ℝ≥0∞) ^ p * maximalSupFunctional Idx F x ^ p :=
    eventually_inf_principal.mpr <| Eventually.of_forall fun N hN ↦ hg_le.mono fun x hx ↦ by
      have hFN_le : ‖F N x‖ₑ ≤ maximalSupFunctional Idx F x := by
        rw [← ofReal_norm, maximalSupFunctional_apply, maximalSupSeminorm_def]
        exact le_iSup_of_le N (le_iSup_of_le hN le_rfl)
      calc ‖F N x - g x‖ₑ ^ p
          ≤ (‖F N x‖ₑ + ‖g x‖ₑ) ^ p := ENNReal.rpow_le_rpow eNorm_sub_le hp.le
        _ ≤ (maximalSupFunctional Idx F x + maximalSupFunctional Idx F x) ^ p :=
            ENNReal.rpow_le_rpow (add_le_add hFN_le hx) hp.le
        _ = (2 : ℝ≥0∞) ^ p * maximalSupFunctional Idx F x ^ p := by
            rw [← two_mul, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  have hF_lim0 : ∀ᵐ x ∂μ,
      Tendsto (fun N ↦ ‖F N x - g x‖ₑ ^ p) (atTop ⊓ 𝓟 Idx) (𝓝 0) :=
    hg_ae.mono fun x hx ↦ by
      have hen0 : Tendsto (fun N ↦ ‖F N x - g x‖ₑ) (atTop ⊓ 𝓟 Idx) (𝓝 0) := by
        simpa only [Function.comp_def, sub_self, eNorm_zero] using
          (continuous_eNorm.tendsto (g x - g x)).comp (hx.sub_const (g x))
      rw [← ENNReal.zero_rpow_of_pos hp]
      exact (ENNReal.continuous_rpow_const.tendsto 0).comp hen0
  have hrpow_tendsto : Tendsto (fun N ↦ (∫⁻ x, ‖F N x - g x‖ₑ ^ p ∂μ) ^ (1 / p))
      (atTop ⊓ 𝓟 Idx) (𝓝 0) := by
    have hlint := tendsto_lintegral_filter_of_dominated_convergence
      (fun x ↦ (2 : ℝ≥0∞) ^ p * maximalSupFunctional Idx F x ^ p)
      hF_meas hF_dom hbound_fin hF_lim0
    simp only [lintegral_zero] at hlint
    rw [← ENNReal.zero_rpow_of_pos h1p]
    exact (ENNReal.continuous_rpow_const.tendsto 0).comp hlint
  refine ⟨g, hg_memLp, hg_ae, hrpow_tendsto.congr' <| eventually_inf_principal.mpr <|
    Eventually.of_forall fun N hN ↦ ?_⟩
  dsimp only
  have hmeas_sub : AEStronglyMeasurable (fun x ↦ F N x - g x) μ :=
    ((hF N hN).sub hg_meas).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hmeas_sub,
    ENNReal.toReal_ofReal hp.le]

/-- Dense-subspace-free operator convergence principle ($0 < p < \infty$, $1 \le r$) for
families $(T_N)_{N \ge 1}$ on a seminormed space. -/
theorem exists_tendsto_ae_and_eLpNorm_operator_of_rVariation {X E : Type*} [MeasurableSpace X]
    [SeminormedAddCommGroup E] (μ : Measure X) {p r C₀ C₁ : ℝ} (hp : 0 < p) (hr : 1 ≤ r)
    (T : ℕ → E → X → ℂ) (v : E) (hmeas : ∀ N, 1 ≤ N → Measurable (T N v))
    (hT₁ : eLpNorm (T 1 v) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C₀ * ‖v‖))
    (hVar : eLpNorm (rVariationFunctional {N : ℕ | 1 ≤ N} r (fun N ↦ T N v))
      (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C₁ * ‖v‖)) :
    ∃ g : X → ℂ, MemLp g (ENNReal.ofReal p) μ ∧
      (∀ᵐ x ∂μ, Tendsto (fun N ↦ T N v x) atTop (𝓝 (g x))) ∧
      Tendsto (fun N ↦ eLpNorm (fun x ↦ T N v x - g x) (ENNReal.ofReal p) μ)
        atTop (𝓝 0) := by
  have hInf : {N : ℕ | 1 ≤ N}.Infinite := Set.Ici_infinite 1
  have hfilter : (atTop : Filter ℕ) ⊓ 𝓟 {N : ℕ | 1 ≤ N} = atTop :=
    inf_eq_left.mpr (le_principal_iff.mpr (eventually_ge_atTop 1))
  obtain ⟨g, hg_mem, hg_ae, hg_lp⟩ := exists_tendsto_ae_and_eLpNorm_of_rVariation μ hInf hp hr
    hmeas (by simp) (memLp_iff.mpr (hT₁.trans_lt ENNReal.ofReal_lt_top))
    (hVar.trans_lt ENNReal.ofReal_lt_top)
  rw [hfilter] at hg_ae hg_lp
  exact ⟨g, hg_mem, hg_ae, hg_lp⟩

/-- A.e.-congruence form of `eLpNorm_maximalSupFunctional_le` at an `ℝ≥0∞` exponent
`0 < q < ⊤` and variational exponent `1 ≤ r`: if `A N = B N` a.e. for all `N` with each `B N`
measurable on `Idx`, then the maximal `eLpNorm` of `A` is bounded by `B N₀` plus the
$r$-variation of `A`. -/
theorem eLpNorm_maximalSupFunctional_of_ae_congr {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (Idx : Set ℕ) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqt : q ≠ ⊤) {r : ℝ} (hr : 1 ≤ r)
    {A B : ℕ → X → ℂ} (hB : ∀ N ∈ Idx, Measurable (B N))
    (hAB : ∀ᵐ x ∂μ, ∀ N : ℕ, A N x = B N x) {N₀ : ℕ} (hN₀ : N₀ ∈ Idx) :
    eLpNorm (maximalSupFunctional Idx A) q μ ≤
      ENNReal.ofReal ((2 : ℝ) ^ max (0 : ℝ) (1 / q.toReal - 1)) *
        (eLpNorm (B N₀) q μ + eLpNorm (rVariationFunctional Idx r A) q μ) := by
  have hmax : maximalSupFunctional Idx A =ᵐ[μ] maximalSupFunctional Idx B :=
    hAB.mono fun x hx ↦ by simp only [maximalSupFunctional_apply, maximalSupSeminorm_def, hx]
  have hvar : rVariationFunctional Idx r B =ᵐ[μ] rVariationFunctional Idx r A :=
    hAB.mono fun x hx ↦ by simp only [rVariationFunctional_apply, rVariationSeminorm_def, hx]
  have hle := eLpNorm_maximalSupFunctional_le μ Idx (ENNReal.toReal_pos hq0 hqt) hr hB
    (N₀ := N₀) hN₀
  rw [ENNReal.ofReal_toReal hqt, eLpNorm_congr_ae hvar] at hle; rwa [eLpNorm_congr_ae hmax]

/-- A.e.-congruence form of `exists_tendsto_ae_and_eLpNorm_of_rVariation` on `{N | k ≤ N}` at an
`ℝ≥0∞` exponent `0 < q < ⊤` and variational exponent `1 ≤ r`. -/
theorem exists_tendsto_ae_and_eLpNorm_of_ae_rVariation {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {k : ℕ} {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqt : q ≠ ⊤) {r : ℝ} (hr : 1 ≤ r)
    {A B : ℕ → X → ℂ} (hB : ∀ N ∈ {N : ℕ | k ≤ N}, Measurable (B N))
    (hAB : ∀ᵐ x ∂μ, ∀ N : ℕ, A N x = B N x) (hBk : MemLp (B k) q μ)
    (hvar : eLpNorm (rVariationFunctional {N : ℕ | k ≤ N} r B) q μ < ⊤) :
    ∃ g : X → ℂ, MemLp g q μ ∧
      (∀ᵐ x ∂μ, Tendsto (fun N ↦ A N x) atTop (𝓝 (g x))) ∧
      Tendsto (fun N ↦ eLpNorm (fun x ↦ A N x - g x) q μ) atTop (𝓝 0) := by
  have hq_eq : ENNReal.ofReal q.toReal = q := ENNReal.ofReal_toReal hqt
  obtain ⟨g, hg_mem, hg_ae, hg_lp⟩ := exists_tendsto_ae_and_eLpNorm_of_rVariation μ
    (Set.Ici_infinite k) (ENNReal.toReal_pos hq0 hqt) hr hB (N₀ := k)
    (by simp) (hq_eq.symm ▸ hBk) (hq_eq.symm ▸ hvar)
  have hfilt : (atTop : Filter ℕ) ⊓ 𝓟 (Ici k) = atTop :=
    inf_eq_left.mpr (le_principal_iff.mpr (eventually_ge_atTop k))
  rw [hq_eq] at hg_mem hg_lp; rw [hfilt] at hg_ae hg_lp
  refine ⟨g, hg_mem, ?_, hg_lp.congr fun N ↦ eLpNorm_congr_ae <| hAB.mono fun x hx ↦ by
    dsimp only; rw [hx N]⟩
  filter_upwards [hg_ae, hAB] with x hx heq; exact hx.congr fun N ↦ (heq N).symm

end VariationalConvergence

end MeasureTheory
