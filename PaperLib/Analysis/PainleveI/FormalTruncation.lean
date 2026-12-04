module

public import PaperLib.Analysis.PainleveI.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Formal Asymptotic Truncations and Boutroux Coordinates for the First Painlevé Equation

This module develops the formal asymptotic partial-sum algebra and Boutroux–Liouville coordinate
transformation for the first Painlevé differential equation $y''(x) = 6 y(x)^2 - x$ on
$(0, \infty)$:

1. **Unified formal asymptotic truncations and exact residual cancellation
   (`ODE.painleveIBranchTerm`, `ODE.painleveIFormalSum`, `ODE.painleveIFormalResidual`)**:
   unified positive/negative ($\sigma = \pm 1$) formal series partial sums $Y_N^\sigma(x)$ on
   $(0, \infty)$, exact cancellation of all powers $x^{(2 - 5m)/2}$ for $0 \le m \le N$ via the
   full convolutional recurrence `ODE.painleveIAlpha_succ_full`, and uniform $O(x^{-(5N + 3)/2})$
   residual bounds on $[1, \infty)$ for all $N \in \mathbb{N}$.
2. **Boutroux–Liouville coordinate transformation (`ODE.boutrouxVar`, `ODE.boutrouxInv`,
   `ODE.isPainleveIOn_of_boutrouxEq`)**: the coordinate bijection
   $s = \frac{4}{5} \cdot 24^{1/4} x^{5/4}$ on $(0, \infty)$ and exact $C^2$ pullback from the
   normal-form second-order equation for $w(s)$ to $y(x) = Y_M^\sigma(x) + x^{-1/8} w(s(x))$.

## Main declarations

- **Unified formal truncations and residuals**: `ODE.painleveIBranchTerm`,
  `ODE.painleveIFormalSum`, `ODE.painleveIFormalResidual`, `ODE.painleveIFormalResidual_eq`,
  `ODE.exists_abs_painleveIFormalResidual_le`, `ODE.exists_abs_painleveIFormalTail_le`.
- **Boutroux–Liouville coordinate transformation**: `ODE.boutrouxScale`, `ODE.boutrouxVar`,
  `ODE.boutrouxInv`, `ODE.boutrouxNonlinearRHS`, `ODE.boutrouxLinCoeff`, `ODE.boutrouxQuadCoeff`,
  `ODE.boutrouxForcing`, `ODE.boutrouxNonlinearRHS_eq_decomp`, `ODE.continuousOn_boutrouxCoeffs`,
  `ODE.exists_boutrouxCoeff_bounds`, `ODE.isPainleveIOn_of_boutrouxEq`.
-/

public section

namespace ODE

open Asymptotics Filter
open scoped Nat Topology

/-! ### 1. Unified Formal Asymptotic Truncations and Exact Residual Cancellation -/

section FormalBranchTruncations

private noncomputable def painleveIBranchCoeff (σ : ℝ) (k : ℕ) : ℝ :=
  -(2 / Real.sqrt 6) * (σ ^ (k + 1) * (painleveIAlpha k : ℝ) * (25 / (8 * Real.sqrt 6)) ^ k)

/-- Unified $k$-th formal asymptotic series term for branch sign $\sigma \in \{+1, -1\}$:
$$T_k^\sigma(x) = -\frac{2}{\sqrt{6}}\,\sigma^{k+1}\,\alpha_k
  \left(\frac{25}{8\sqrt{6}}\right)^k x^{-(5k - 1)/2}.$$ -/
noncomputable def painleveIBranchTerm (σ : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  -(2 / Real.sqrt 6) *
    (σ ^ (k + 1) * (painleveIAlpha k : ℝ) * (25 / (8 * Real.sqrt 6)) ^ k *
      x ^ (-((5 * (k : ℝ) - 1) / 2)))

lemma painleveIBranchTerm_def (σ : ℝ) (k : ℕ) (x : ℝ) :
    painleveIBranchTerm σ k x =
      -(2 / Real.sqrt 6) *
        (σ ^ (k + 1) * (painleveIAlpha k : ℝ) * (25 / (8 * Real.sqrt 6)) ^ k *
          x ^ (-((5 * (k : ℝ) - 1) / 2))) := by rfl

private lemma painleveIBranchTerm_eq_coeff_mul (σ : ℝ) (k : ℕ) (x : ℝ) :
    painleveIBranchTerm σ k x =
      painleveIBranchCoeff σ k * x ^ (-((5 * (k : ℝ) - 1) / 2)) := by
  rw [painleveIBranchTerm_def]; dsimp [painleveIBranchCoeff]; ring

@[simp]
theorem painleveIBranchTerm_one_eq_posTerm (k : ℕ) (x : ℝ) :
    painleveIBranchTerm 1 k x = painleveIPosTerm k x := by
  rw [painleveIBranchTerm_def, painleveIPosTerm_def, one_pow, one_mul]

@[simp]
theorem painleveIBranchTerm_neg_one_eq_negTerm (k : ℕ) (x : ℝ) :
    painleveIBranchTerm (-1) k x = painleveINegTerm k x := by
  rw [painleveIBranchTerm_def, painleveINegTerm_def, pow_succ]; ring

/-- Leading $k = 0$ term of `painleveIBranchTerm σ` for $x > 0$:
`painleveIBranchTerm σ 0 x = σ * √(x / 6)`. -/
theorem painleveIBranchTerm_zero (σ : ℝ) {x : ℝ} (hx : 0 < x) :
    painleveIBranchTerm σ 0 x = σ * Real.sqrt (x / 6) := by
  rw [painleveIBranchTerm_def, painleveIAlpha_zero,
    show -((5 * ((0 : ℕ) : ℝ) - 1) / 2) = (1 / 2 : ℝ) by norm_num, pow_zero, pow_one,
    ← Real.sqrt_eq_rpow, Real.sqrt_div hx.le]
  push_cast; ring

private lemma hasDerivAt_painleveIBranchTerm (σ : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (painleveIBranchTerm σ k)
      (painleveIBranchCoeff σ k * (-((5 * (k : ℝ) - 1) / 2)) *
        x ^ (-((5 * (k : ℝ) + 1) / 2))) x := by
  rw [funext (painleveIBranchTerm_eq_coeff_mul σ k)]
  refine ((Real.hasDerivAt_rpow_const (p := -((5 * (k : ℝ) - 1) / 2))
    (Or.inl hx.ne')).const_mul (painleveIBranchCoeff σ k)).congr_deriv ?_
  rw [show -((5 * (k : ℝ) - 1) / 2) - 1 = -((5 * (k : ℝ) + 1) / 2) by ring]
  ring

private lemma hasDerivAt_deriv_painleveIBranchTerm (σ : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (painleveIBranchTerm σ k))
      (painleveIBranchCoeff σ k * ((25 * (k : ℝ) ^ 2 - 1) / 4) *
        x ^ (-((5 * (k : ℝ) + 3) / 2))) x := by
  have heq : deriv (painleveIBranchTerm σ k) =ᶠ[𝓝 x] fun z ↦
      painleveIBranchCoeff σ k * (-((5 * (k : ℝ) - 1) / 2)) *
        z ^ (-((5 * (k : ℝ) + 1) / 2)) := by
    filter_upwards [Ioi_mem_nhds hx] with z hz
    exact (hasDerivAt_painleveIBranchTerm σ k hz).deriv
  have hd := ((Real.hasDerivAt_rpow_const (p := -((5 * (k : ℝ) + 1) / 2))
    (Or.inl hx.ne')).const_mul
      (painleveIBranchCoeff σ k * (-((5 * (k : ℝ) - 1) / 2)))).congr_of_eventuallyEq heq
  refine hd.congr_deriv ?_
  rw [show -((5 * (k : ℝ) + 1) / 2) - 1 = -((5 * (k : ℝ) + 3) / 2) by ring]
  ring

private lemma contDiffOn_painleveIBranchTerm (σ : ℝ) (k : ℕ) :
    ContDiffOn ℝ ⊤ (painleveIBranchTerm σ k) (Set.Ioi 0) := by
  rw [funext (painleveIBranchTerm_eq_coeff_mul σ k)]
  refine contDiffOn_const.mul (fun x hx ↦ ?_)
  exact (ContDiffAt.rpow_const_of_ne contDiffAt_id hx.ne').contDiffWithinAt

/-- Order-$N$ formal Painlevé I asymptotic partial sum $Y_N^\sigma(x) = \sum_{k=0}^N T_k^\sigma(x)$.
-/
noncomputable def painleveIFormalSum (σ : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), painleveIBranchTerm σ k x

lemma painleveIFormalSum_def (σ : ℝ) (N : ℕ) (x : ℝ) :
    painleveIFormalSum σ N x = ∑ k ∈ Finset.range (N + 1), painleveIBranchTerm σ k x := by rfl

@[simp]
theorem painleveIFormalSum_one_eq (N : ℕ) (x : ℝ) :
    painleveIFormalSum 1 N x = ∑ k ∈ Finset.range (N + 1), painleveIPosTerm k x := by
  simp [painleveIFormalSum_def]

@[simp]
theorem painleveIFormalSum_neg_one_eq (N : ℕ) (x : ℝ) :
    painleveIFormalSum (-1) N x = ∑ k ∈ Finset.range (N + 1), painleveINegTerm k x := by
  simp [painleveIFormalSum_def]

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `painleveIFormalSum σ N` on $(0, \infty)$. -/
theorem contDiffOn_painleveIFormalSum (σ : ℝ) (N : ℕ) :
    ContDiffOn ℝ ⊤ (painleveIFormalSum σ N) (Set.Ioi 0) := by
  rw [funext (painleveIFormalSum_def σ N)]
  exact ContDiffOn.sum fun k _ ↦ contDiffOn_painleveIBranchTerm σ k

private lemma hasDerivAt_painleveIFormalSum (σ : ℝ) (N : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (painleveIFormalSum σ N)
      (∑ k ∈ Finset.range (N + 1),
        painleveIBranchCoeff σ k * (-((5 * (k : ℝ) - 1) / 2)) *
          x ^ (-((5 * (k : ℝ) + 1) / 2))) x := by
  rw [funext (painleveIFormalSum_def σ N)]
  exact HasDerivAt.fun_sum fun k _ ↦ hasDerivAt_painleveIBranchTerm σ k hx

private lemma deriv_deriv_painleveIFormalSum (σ : ℝ) (N : ℕ) {x : ℝ} (hx : 0 < x) :
    deriv (deriv (painleveIFormalSum σ N)) x =
      ∑ k ∈ Finset.range (N + 1),
        painleveIBranchCoeff σ k * ((25 * (k : ℝ) ^ 2 - 1) / 4) *
          x ^ (-((5 * (k : ℝ) + 3) / 2)) := by
  have heq : deriv (painleveIFormalSum σ N) =ᶠ[𝓝 x] fun z ↦
      ∑ k ∈ Finset.range (N + 1), deriv (painleveIBranchTerm σ k) z := by
    filter_upwards [Ioi_mem_nhds hx] with z hz
    rw [(hasDerivAt_painleveIFormalSum σ N hz).deriv]
    exact Finset.sum_congr rfl fun k _ ↦ (hasDerivAt_painleveIBranchTerm σ k hz).deriv.symm
  have hd_sum : HasDerivAt (fun z ↦ ∑ k ∈ Finset.range (N + 1), deriv (painleveIBranchTerm σ k) z)
      (∑ k ∈ Finset.range (N + 1),
        painleveIBranchCoeff σ k * ((25 * (k : ℝ) ^ 2 - 1) / 4) *
          x ^ (-((5 * (k : ℝ) + 3) / 2))) x :=
    HasDerivAt.fun_sum fun k _ ↦ hasDerivAt_deriv_painleveIBranchTerm σ k hx
  exact (hd_sum.congr_of_eventuallyEq heq).deriv

/-- Formal Painlevé I differential residual
$R_N^\sigma(x) = (Y_N^\sigma)''(x) - (6 Y_N^\sigma(x)^2 - x)$. -/
noncomputable def painleveIFormalResidual (σ : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  deriv (deriv (painleveIFormalSum σ N)) x - (6 * (painleveIFormalSum σ N x) ^ 2 - x)

lemma painleveIFormalResidual_def (σ : ℝ) (N : ℕ) (x : ℝ) :
    painleveIFormalResidual σ N x =
      deriv (deriv (painleveIFormalSum σ N)) x -
        (6 * (painleveIFormalSum σ N x) ^ 2 - x) := by rfl

private lemma six_mul_branchCoeff_mul {σ : ℝ} (hσ : σ ^ 2 = 1) (i j : ℕ) :
    6 * painleveIBranchCoeff σ i * painleveIBranchCoeff σ j =
      4 * σ ^ (i + j) * (painleveIAlpha i : ℝ) * (painleveIAlpha j : ℝ) *
        (25 / (8 * Real.sqrt 6)) ^ (i + j) := by
  dsimp [painleveIBranchCoeff]
  have hsq6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  have hσpow : σ ^ (i + 1) * σ ^ (j + 1) = σ ^ (i + j) := by
    calc σ ^ (i + 1) * σ ^ (j + 1) = σ ^ ((i + 1) + (j + 1)) := (pow_add σ _ _).symm
      _ = σ ^ (i + j) * σ ^ 2 := by rw [show (i + 1) + (j + 1) = i + j + 2 by omega, pow_add]
      _ = σ ^ (i + j) := by rw [hσ, mul_one]
  calc 6 * (-(2 / Real.sqrt 6) *
          (σ ^ (i + 1) * (painleveIAlpha i : ℝ) * (25 / (8 * Real.sqrt 6)) ^ i)) *
        (-(2 / Real.sqrt 6) *
          (σ ^ (j + 1) * (painleveIAlpha j : ℝ) * (25 / (8 * Real.sqrt 6)) ^ j))
    _ = (24 / (Real.sqrt 6 * Real.sqrt 6)) * (σ ^ (i + 1) * σ ^ (j + 1)) *
          (painleveIAlpha i : ℝ) * (painleveIAlpha j : ℝ) *
          ((25 / (8 * Real.sqrt 6)) ^ i * (25 / (8 * Real.sqrt 6)) ^ j) := by ring
    _ = 4 * σ ^ (i + j) * (painleveIAlpha i : ℝ) * (painleveIAlpha j : ℝ) *
          (25 / (8 * Real.sqrt 6)) ^ (i + j) := by
      rw [hsq6, hσpow, ← pow_add]; norm_num

private lemma branchCoeff_secondDeriv_eq (σ : ℝ) (k : ℕ) :
    painleveIBranchCoeff σ k * ((25 * (k : ℝ) ^ 2 - 1) / 4) =
      -4 * ((25 * (k : ℝ) ^ 2 - 1) / 25) * σ ^ (k + 1) * (painleveIAlpha k : ℝ) *
        (25 / (8 * Real.sqrt 6)) ^ (k + 1) := by
  dsimp [painleveIBranchCoeff]
  have hrel : (2 / Real.sqrt 6 : ℝ) = 16 / 25 * (25 / (8 * Real.sqrt 6)) := by
    have : Real.sqrt 6 ≠ 0 := by positivity
    field_simp; ring
  rw [hrel, pow_succ]
  ring

private lemma six_mul_branchTerm_mul {σ : ℝ} (hσ : σ ^ 2 = 1) (i j : ℕ) {x : ℝ} (hx : 0 < x) :
    6 * (painleveIBranchTerm σ i x * painleveIBranchTerm σ j x) =
      4 * σ ^ (i + j) * (painleveIAlpha i : ℝ) * (painleveIAlpha j : ℝ) *
        (25 / (8 * Real.sqrt 6)) ^ (i + j) *
        x ^ ((2 - 5 * ((i + j : ℕ) : ℝ)) / 2) := by
  rw [painleveIBranchTerm_eq_coeff_mul, painleveIBranchTerm_eq_coeff_mul]
  have hrpow : x ^ (-((5 * (i : ℝ) - 1) / 2)) * x ^ (-((5 * (j : ℝ) - 1) / 2)) =
      x ^ ((2 - 5 * ((i + j : ℕ) : ℝ)) / 2) := by
    rw [← Real.rpow_add hx]; congr 1; push_cast; ring
  calc 6 * (painleveIBranchCoeff σ i * x ^ (-((5 * (i : ℝ) - 1) / 2)) *
          (painleveIBranchCoeff σ j * x ^ (-((5 * (j : ℝ) - 1) / 2))))
    _ = (6 * painleveIBranchCoeff σ i * painleveIBranchCoeff σ j) *
          (x ^ (-((5 * (i : ℝ) - 1) / 2)) * x ^ (-((5 * (j : ℝ) - 1) / 2))) := by ring
    _ = 4 * σ ^ (i + j) * (painleveIAlpha i : ℝ) * (painleveIAlpha j : ℝ) *
          (25 / (8 * Real.sqrt 6)) ^ (i + j) *
          x ^ ((2 - 5 * ((i + j : ℕ) : ℝ)) / 2) := by
      rw [six_mul_branchCoeff_mul hσ, hrpow]

/-- **Exact formal Painlevé I residual identity:** for $\sigma^2 = 1$, $N \ge 1$, and $x > 0$, all
powers up to $m = N$ cancel identically, leaving only terms of homogeneity $m \ge N + 1$:
$$R_N^\sigma(x) = (T_N^\sigma)''(x)
  - 6 \sum_{\substack{0 \le i, j \le N \\ N + 1 \le i + j}} T_i^\sigma(x)\, T_j^\sigma(x).$$ -/
theorem painleveIFormalResidual_eq {σ : ℝ} (hσ : σ ^ 2 = 1) {N : ℕ} (hN : 1 ≤ N)
    {x : ℝ} (hx : 0 < x) :
    painleveIFormalResidual σ N x =
      deriv (deriv (painleveIBranchTerm σ N)) x -
      6 * ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
            (fun p ↦ N + 1 ≤ p.1 + p.2),
          painleveIBranchTerm σ p.1 x * painleveIBranchTerm σ p.2 x := by
  rw [(hasDerivAt_deriv_painleveIBranchTerm σ N hx).deriv,
    painleveIFormalResidual_def, deriv_deriv_painleveIFormalSum σ N hx,
    painleveIFormalSum_def, sq, Finset.sum_mul_sum, ← Finset.sum_product']
  let P := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
  have hsplit := (Finset.sum_filter_add_sum_filter_not P
    (fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ N)
    (fun p ↦ painleveIBranchTerm σ p.1 x * painleveIBranchTerm σ p.2 x)).symm
  have hnot : P.filter (fun p : ℕ × ℕ ↦ ¬ (p.1 + p.2 ≤ N)) =
      P.filter (fun p : ℕ × ℕ ↦ N + 1 ≤ p.1 + p.2) := by
    ext p; simp only [Finset.mem_filter]; exact and_congr_right fun _ ↦ by omega
  rw [hnot] at hsplit
  rw [show ∑ x_1 ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        painleveIBranchTerm σ x_1.1 x * painleveIBranchTerm σ x_1.2 x =
      (∑ p ∈ P.filter (fun p ↦ p.1 + p.2 ≤ N),
        painleveIBranchTerm σ p.1 x * painleveIBranchTerm σ p.2 x) +
      (∑ p ∈ P.filter (fun p ↦ N + 1 ≤ p.1 + p.2),
        painleveIBranchTerm σ p.1 x * painleveIBranchTerm σ p.2 x) from hsplit]
  have hfib : (∑ p ∈ P.filter (fun p ↦ p.1 + p.2 ≤ N),
        painleveIBranchTerm σ p.1 x * painleveIBranchTerm σ p.2 x) =
      ∑ m ∈ Finset.range (N + 1),
        ∑ i ∈ Finset.range (m + 1),
          painleveIBranchTerm σ i x * painleveIBranchTerm σ (m - i) x := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun p : ℕ × ℕ ↦ p.1 + p.2) (t := Finset.range (N + 1))
      (fun p hp ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hp).2; omega))]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    symm
    refine Finset.sum_bij (fun i _ ↦ (i, m - i)) ?_ ?_ ?_ ?_
    · intro i hi
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr (by omega)⟩
      · dsimp; omega
      · dsimp; omega
    · intro i₁ _ i₂ _ heq
      exact congrArg Prod.fst heq
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp1, hsum_eq⟩
      rcases Finset.mem_filter.mp hp1 with ⟨hpP, _⟩
      rcases Finset.mem_product.mp hpP with ⟨hp_fst, hp_snd⟩
      have := Finset.mem_range.mp hp_fst
      have := Finset.mem_range.mp hp_snd
      refine ⟨p.1, Finset.mem_range.mpr (by omega), ?_⟩
      exact Prod.ext rfl (by dsimp; omega)
    · intros; rfl
  rw [hfib, mul_add, Finset.sum_range_succ _ N]
  suffices hcancel :
      (∑ k ∈ Finset.range N,
        painleveIBranchCoeff σ k * ((25 * (k : ℝ) ^ 2 - 1) / 4) *
          x ^ (-((5 * (k : ℝ) + 3) / 2))) =
      6 * (∑ m ∈ Finset.range (N + 1),
        ∑ i ∈ Finset.range (m + 1),
          painleveIBranchTerm σ i x * painleveIBranchTerm σ (m - i) x) - x by
    dsimp [P]; linarith
  have hm0_split : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hm0_split, Finset.sum_insert (by simp), mul_add]
  have hm0 : 6 * (∑ i ∈ Finset.range 1,
      painleveIBranchTerm σ i x * painleveIBranchTerm σ (0 - i) x) = x := by
    rw [Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
      painleveIBranchTerm_zero σ hx]
    calc 6 * (σ * Real.sqrt (x / 6) * (σ * Real.sqrt (x / 6)))
      _ = σ ^ 2 * (6 * (Real.sqrt (x / 6) ^ 2)) := by ring
      _ = x := by rw [hσ, Real.sq_sqrt (by positivity)]; ring
  rw [hm0, show x + 6 * (∑ x_1 ∈ Finset.Icc 1 N, ∑ i ∈ Finset.range (x_1 + 1),
        painleveIBranchTerm σ i x * painleveIBranchTerm σ (x_1 - i) x) - x =
      ∑ m ∈ Finset.Icc 1 N, 6 * ∑ i ∈ Finset.range (m + 1),
        painleveIBranchTerm σ i x * painleveIBranchTerm σ (m - i) x by
    rw [Finset.mul_sum]; ring]
  have hreindex : (∑ m ∈ Finset.Icc 1 N, 6 * ∑ i ∈ Finset.range (m + 1),
        painleveIBranchTerm σ i x * painleveIBranchTerm σ (m - i) x) =
      ∑ k ∈ Finset.range N, 6 * ∑ i ∈ Finset.range (k + 2),
        painleveIBranchTerm σ i x * painleveIBranchTerm σ (k + 1 - i) x := by
    symm
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc]; have := Finset.mem_range.mp hk; omega
    · intro k₁ _ k₂ _ h; omega
    · intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmN⟩
      exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intros; rfl
  rw [hreindex]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mul_sum]
  have hsum_terms : (∑ i ∈ Finset.range (k + 2),
        6 * (painleveIBranchTerm σ i x * painleveIBranchTerm σ (k + 1 - i) x)) =
      (∑ i ∈ Finset.range (k + 2),
        (painleveIAlpha i : ℝ) * (painleveIAlpha (k + 1 - i) : ℝ)) *
        (4 * σ ^ (k + 1) * (25 / (8 * Real.sqrt 6)) ^ (k + 1) *
          x ^ (-((5 * (k : ℝ) + 3) / 2))) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [six_mul_branchTerm_mul hσ i (k + 1 - i) hx, Nat.add_sub_cancel' hik,
      show (2 - 5 * ((k + 1 : ℕ) : ℝ)) / 2 = -((5 * (k : ℝ) + 3) / 2) by push_cast; ring]
    ring
  rw [hsum_terms, branchCoeff_secondDeriv_eq]
  suffices hrec : -((25 * (k : ℝ) ^ 2 - 1) / 25) * (painleveIAlpha k : ℝ) =
      ∑ i ∈ Finset.range (k + 2),
        (painleveIAlpha i : ℝ) * (painleveIAlpha (k + 1 - i) : ℝ) by
    calc -4 * ((25 * (k : ℝ) ^ 2 - 1) / 25) * σ ^ (k + 1) * (painleveIAlpha k : ℝ) *
            (25 / (8 * Real.sqrt 6)) ^ (k + 1) * x ^ (-((5 * (k : ℝ) + 3) / 2))
      _ = (-((25 * (k : ℝ) ^ 2 - 1) / 25) * (painleveIAlpha k : ℝ)) *
            (4 * σ ^ (k + 1) * (25 / (8 * Real.sqrt 6)) ^ (k + 1) *
              x ^ (-((5 * (k : ℝ) + 3) / 2))) := by ring
      _ = _ := by rw [hrec]
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [show Finset.range 2 = {0, 1} from rfl]
    simp [painleveIAlpha_zero, painleveIAlpha_one]; norm_num
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hsplit_i : Finset.range (k + 2) = insert 0 (insert (k + 1) (Finset.Icc 1 k)) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h0_not_mem : (0 : ℕ) ∉ insert (k + 1) (Finset.Icc 1 k) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hk1_not_mem : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit_i, Finset.sum_insert h0_not_mem, Finset.sum_insert hk1_not_mem]
    simp only [Nat.sub_zero, Nat.sub_self, painleveIAlpha_zero, Rat.cast_neg, Rat.cast_div,
      Rat.cast_one, Rat.cast_ofNat]
    have hfull : (painleveIAlpha (k + 1) : ℝ) =
        (25 * (k : ℝ) ^ 2 - 1) / 25 * (painleveIAlpha k : ℝ) +
          ∑ j ∈ Finset.Icc 1 k, (painleveIAlpha j : ℝ) * (painleveIAlpha (k + 1 - j) : ℝ) := by
      exact_mod_cast painleveIAlpha_succ_full hk1
    linarith

/-- Uniform $O(x^{-(5N + 3)/2})$ bound on `painleveIFormalResidual σ N` across $[1, \infty)$ for
every $N \in \mathbb{N}$ and $\sigma^2 = 1$. -/
theorem exists_abs_painleveIFormalResidual_le {σ : ℝ} (hσ : σ ^ 2 = 1) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |painleveIFormalResidual σ N x| ≤ C * x ^ (-((5 * (N : ℝ) + 3) / 2)) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · refine ⟨|painleveIBranchCoeff σ 0 * (-1 / 4)| + 1, by positivity, fun x hx ↦ ?_⟩
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    rw [painleveIFormalResidual_def, deriv_deriv_painleveIFormalSum σ 0 hx_pos,
      painleveIFormalSum_def, Finset.range_one, Finset.sum_singleton, Finset.sum_singleton,
      painleveIBranchTerm_zero σ hx_pos]
    have hsq : 6 * (σ * Real.sqrt (x / 6)) ^ 2 - x = 0 := by
      calc 6 * (σ * Real.sqrt (x / 6)) ^ 2 - x
        _ = σ ^ 2 * (6 * Real.sqrt (x / 6) ^ 2) - x := by ring
        _ = 0 := by rw [hσ, Real.sq_sqrt (by positivity)]; ring
    rw [hsq, sub_zero, Nat.cast_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_sub,
      zero_add]
    rw [abs_mul, Real.abs_rpow_of_nonneg hx_pos.le, abs_of_pos hx_pos]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hx_pos.le _)
  · have hN : 1 ≤ N := Nat.pos_of_ne_zero hN0
    let Q := (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter fun p ↦ N + 1 ≤ p.1 + p.2
    let C : ℝ := |painleveIBranchCoeff σ N * ((25 * (N : ℝ) ^ 2 - 1) / 4)| +
      6 * (∑ p ∈ Q, |painleveIBranchCoeff σ p.1 * painleveIBranchCoeff σ p.2|) + 1
    refine ⟨C, by dsimp [C]; positivity, fun x hx ↦ ?_⟩
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    rw [painleveIFormalResidual_eq hσ hN hx_pos,
      (hasDerivAt_deriv_painleveIBranchTerm σ N hx_pos).deriv]
    have h1 : |painleveIBranchCoeff σ N * ((25 * (N : ℝ) ^ 2 - 1) / 4) *
          x ^ (-((5 * (N : ℝ) + 3) / 2))| =
        |painleveIBranchCoeff σ N * ((25 * (N : ℝ) ^ 2 - 1) / 4)| *
          x ^ (-((5 * (N : ℝ) + 3) / 2)) := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
    have h2 : |6 * ∑ p ∈ Q, painleveIBranchTerm σ p.1 x * painleveIBranchTerm σ p.2 x| ≤
        6 * (∑ p ∈ Q, |painleveIBranchCoeff σ p.1 * painleveIBranchCoeff σ p.2|) *
          x ^ (-((5 * (N : ℝ) + 3) / 2)) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
      have hpN : N + 1 ≤ p.1 + p.2 := (Finset.mem_filter.mp hp).2
      rw [painleveIBranchTerm_eq_coeff_mul, painleveIBranchTerm_eq_coeff_mul,
        show painleveIBranchCoeff σ p.1 * x ^ (-((5 * (p.1 : ℝ) - 1) / 2)) *
            (painleveIBranchCoeff σ p.2 * x ^ (-((5 * (p.2 : ℝ) - 1) / 2))) =
          (painleveIBranchCoeff σ p.1 * painleveIBranchCoeff σ p.2) *
            (x ^ (-((5 * (p.1 : ℝ) - 1) / 2)) * x ^ (-((5 * (p.2 : ℝ) - 1) / 2))) by ring,
        ← Real.rpow_add hx_pos, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx ?_) (abs_nonneg _)
      have hp_cast : ((N + 1 : ℕ) : ℝ) ≤ (p.1 : ℝ) + (p.2 : ℝ) := by exact_mod_cast hpN
      push_cast at hp_cast; linarith
    calc |painleveIBranchCoeff σ N * ((25 * (N : ℝ) ^ 2 - 1) / 4) *
            x ^ (-((5 * (N : ℝ) + 3) / 2)) -
          6 * ∑ p ∈ Q, painleveIBranchTerm σ p.1 x * painleveIBranchTerm σ p.2 x|
      _ ≤ |painleveIBranchCoeff σ N * ((25 * (N : ℝ) ^ 2 - 1) / 4) *
            x ^ (-((5 * (N : ℝ) + 3) / 2))| +
          |6 * ∑ p ∈ Q, painleveIBranchTerm σ p.1 x * painleveIBranchTerm σ p.2 x| :=
        abs_sub _ _
      _ ≤ C * x ^ (-((5 * (N : ℝ) + 3) / 2)) := by
        rw [h1]
        have hpos_rpow : 0 ≤ x ^ (-((5 * (N : ℝ) + 3) / 2)) := Real.rpow_nonneg hx_pos.le _
        dsimp [C]; nlinarith

/-- Uniform $O(x^{-2})$ bound on the subleading formal sum
$Y_N^\sigma(x) - \sigma\sqrt{x / 6} = \sum_{k=1}^N T_k^\sigma(x)$ for $x \ge 1$. -/
theorem exists_abs_painleveIFormalTail_le (σ : ℝ) (N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x : ℝ, 1 ≤ x →
      |painleveIFormalSum σ N x - σ * Real.sqrt (x / 6)| ≤ D * x ^ (-2 : ℝ) := by
  refine ⟨∑ k ∈ Finset.Icc 1 N, |painleveIBranchCoeff σ k|,
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hsplit : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [painleveIFormalSum_def, hsplit, Finset.sum_insert (by simp),
    painleveIBranchTerm_zero σ hx_pos, add_sub_cancel_left, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  rw [painleveIBranchTerm_eq_coeff_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
    (abs_nonneg _)

end FormalBranchTruncations

/-! ### 2. Boutroux–Liouville Coordinate Transformation and $C^2$ Pullback -/

section BoutrouxCoordinates

/-- The Boutroux–Liouville scaling constant $\alpha_0 = 24^{1/4}$ satisfying
$\alpha_0^2 = 2\sqrt{6}$ and $\alpha_0^4 = 24$. -/
noncomputable def boutrouxScale : ℝ := (24 : ℝ) ^ (1 / 4 : ℝ)

lemma boutrouxScale_def : boutrouxScale = (24 : ℝ) ^ (1 / 4 : ℝ) := by rfl

/-- Strict positivity of `boutrouxScale`. -/
theorem boutrouxScale_pos : 0 < boutrouxScale := by
  rw [boutrouxScale_def]; positivity

/-- Exact square identity `boutrouxScale ^ 2 = 2 * √6`. -/
theorem boutrouxScale_sq : boutrouxScale ^ 2 = 2 * Real.sqrt 6 := by
  have hpos1 : 0 ≤ boutrouxScale ^ 2 := sq_nonneg _
  have hpos2 : 0 ≤ 2 * Real.sqrt 6 := by positivity
  rw [← sq_eq_sq₀ hpos1 hpos2, boutrouxScale_def, ← Real.rpow_natCast _ 2,
    ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 24) _),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 24),
    show (1 / 4 : ℝ) * ((2 : ℕ) * (2 : ℕ)) = 1 by push_cast; ring, Real.rpow_one, mul_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

/-- Boutroux independent variable $s(x) = \frac{4}{5} \cdot 24^{1/4} x^{5/4}$. -/
noncomputable def boutrouxVar (x : ℝ) : ℝ :=
  4 / 5 * boutrouxScale * x ^ (5 / 4 : ℝ)

lemma boutrouxVar_def (x : ℝ) : boutrouxVar x = 4 / 5 * boutrouxScale * x ^ (5 / 4 : ℝ) := by rfl

/-- Inverse Boutroux coordinate $x(s) = \left(\frac{5}{4 \cdot 24^{1/4}} s\right)^{4/5}$. -/
noncomputable def boutrouxInv (s : ℝ) : ℝ :=
  (5 / (4 * boutrouxScale) * s) ^ (4 / 5 : ℝ)

lemma boutrouxInv_def (s : ℝ) :
    boutrouxInv s = (5 / (4 * boutrouxScale) * s) ^ (4 / 5 : ℝ) := by rfl

/-- Positivity of `boutrouxVar x` for $x > 0$. -/
theorem boutrouxVar_pos {x : ℝ} (hx : 0 < x) : 0 < boutrouxVar x := by
  rw [boutrouxVar_def]; have := boutrouxScale_pos; positivity

/-- Positivity of `boutrouxInv s` for $s > 0$. -/
theorem boutrouxInv_pos {s : ℝ} (hs : 0 < s) : 0 < boutrouxInv s := by
  rw [boutrouxInv_def]; have := boutrouxScale_pos; positivity

@[simp]
theorem boutrouxInv_boutrouxVar {x : ℝ} (hx : 0 ≤ x) :
    boutrouxInv (boutrouxVar x) = x := by
  rw [boutrouxInv_def, boutrouxVar_def]
  have hne : boutrouxScale ≠ 0 := boutrouxScale_pos.ne'
  have hcancel : 5 / (4 * boutrouxScale) * (4 / 5 * boutrouxScale * x ^ (5 / 4 : ℝ)) =
      x ^ (5 / 4 : ℝ) := by field_simp
  rw [hcancel, ← Real.rpow_mul hx]; norm_num

@[simp]
theorem boutrouxVar_boutrouxInv {s : ℝ} (hs : 0 ≤ s) :
    boutrouxVar (boutrouxInv s) = s := by
  rw [boutrouxVar_def, boutrouxInv_def]
  have hpos : 0 < boutrouxScale := boutrouxScale_pos
  have hnonneg : 0 ≤ 5 / (4 * boutrouxScale) * s := by positivity
  rw [← Real.rpow_mul hnonneg, show (4 / 5 : ℝ) * (5 / 4) = 1 by norm_num, Real.rpow_one]
  field_simp

/-- Strict monotonicity of `boutrouxVar` on $[0, \infty)$: if $x > x_0 \ge 0$, then
`boutrouxVar x > boutrouxVar x₀`. -/
theorem boutrouxVar_lt_boutrouxVar {x₀ x : ℝ} (hx₀ : 0 ≤ x₀) (hlt : x₀ < x) :
    boutrouxVar x₀ < boutrouxVar x := by
  rw [boutrouxVar_def, boutrouxVar_def]
  have := boutrouxScale_pos
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx₀ hlt (by norm_num)) (by positivity)

/-- First derivative of `boutrouxVar` for $x > 0$: $s'(x) = 24^{1/4} x^{1/4}$. -/
theorem hasDerivAt_boutrouxVar {x : ℝ} (hx : 0 < x) :
    HasDerivAt boutrouxVar (boutrouxScale * x ^ (1 / 4 : ℝ)) x := by
  rw [funext boutrouxVar_def]
  refine ((Real.hasDerivAt_rpow_const (p := (5 / 4 : ℝ))
    (Or.inl hx.ne')).const_mul (4 / 5 * boutrouxScale)).congr_deriv ?_
  rw [show (5 / 4 : ℝ) - 1 = 1 / 4 by norm_num]; ring

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `boutrouxVar` on $(0, \infty)$. -/
theorem contDiffOn_boutrouxVar : ContDiffOn ℝ ⊤ boutrouxVar (Set.Ioi 0) := by
  rw [funext boutrouxVar_def]
  exact contDiffOn_const.mul fun x hx ↦
    (ContDiffAt.rpow_const_of_ne contDiffAt_id hx.ne').contDiffWithinAt

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `boutrouxInv` on $(0, \infty)$. -/
theorem contDiffOn_boutrouxInv : ContDiffOn ℝ ⊤ boutrouxInv (Set.Ioi 0) := by
  rw [funext boutrouxInv_def]
  intro s hs
  have hpos : 0 < 5 / (4 * boutrouxScale) * s := by
    have := boutrouxScale_pos; have : 0 < s := hs; positivity
  exact (ContDiffAt.rpow_const_of_ne (contDiffAt_const.mul contDiffAt_id)
    hpos.ne').contDiffWithinAt

/-- Full nonlinear right-hand side $G_M^\sigma(s, w_0)$ in the Boutroux normal-form ODE
$w''(s) = \sigma w(s) + G_M^\sigma(s, w(s))$. -/
noncomputable def boutrouxNonlinearRHS (σ : ℝ) (M : ℕ) (s w₀ : ℝ) : ℝ :=
  let x := boutrouxInv s
  1 / (boutrouxScale ^ 2 * x ^ (3 / 8 : ℝ)) *
    (-(9 / 64) * x ^ (-(17 / 8 : ℝ)) * w₀ +
      12 * painleveIFormalSum σ M x * x ^ (-(1 / 8 : ℝ)) * w₀ +
      6 * (x ^ (-(1 / 8 : ℝ)) * w₀) ^ 2 -
      painleveIFormalResidual σ M x) - σ * w₀

/-- Linear perturbation coefficient $q_M^\sigma(s)$ of `boutrouxNonlinearRHS`. -/
noncomputable def boutrouxLinCoeff (σ : ℝ) (M : ℕ) (s : ℝ) : ℝ :=
  let x := boutrouxInv s
  1 / boutrouxScale ^ 2 *
    (-(9 / 64) * x ^ (-(5 / 2 : ℝ)) +
      12 * (painleveIFormalSum σ M x - σ * Real.sqrt (x / 6)) * x ^ (-(1 / 2 : ℝ)))

/-- Quadratic nonlinearity coefficient $\beta(s)$ of `boutrouxNonlinearRHS`. -/
noncomputable def boutrouxQuadCoeff (s : ℝ) : ℝ :=
  6 / boutrouxScale ^ 2 * (boutrouxInv s) ^ (-(5 / 8 : ℝ))

/-- Inhomogeneous residual forcing term $f_M^\sigma(s)$ of `boutrouxNonlinearRHS`. -/
noncomputable def boutrouxForcing (σ : ℝ) (M : ℕ) (s : ℝ) : ℝ :=
  -(1 / (boutrouxScale ^ 2 * (boutrouxInv s) ^ (3 / 8 : ℝ))) *
    painleveIFormalResidual σ M (boutrouxInv s)

/-- Exact polynomial decomposition of `boutrouxNonlinearRHS` in $w_0$ for $s > 0$: the leading
$\sigma\sqrt{x / 6}$ balance cancels $-\sigma w_0$ identically. -/
theorem boutrouxNonlinearRHS_eq_decomp (σ : ℝ) (M : ℕ) {s : ℝ} (hs : 0 < s) (w₀ : ℝ) :
    boutrouxNonlinearRHS σ M s w₀ =
      boutrouxLinCoeff σ M s * w₀ + boutrouxQuadCoeff s * w₀ ^ 2 + boutrouxForcing σ M s := by
  dsimp [boutrouxNonlinearRHS, boutrouxLinCoeff, boutrouxQuadCoeff, boutrouxForcing]
  set x := boutrouxInv s
  have hx : 0 < x := boutrouxInv_pos hs
  have hscale_ne : boutrouxScale ^ 2 ≠ 0 := (sq_pos_of_pos boutrouxScale_pos).ne'
  have hx38_ne : x ^ (3 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hp1 : x ^ (-(17 / 8 : ℝ)) / x ^ (3 / 8 : ℝ) = x ^ (-(5 / 2 : ℝ)) := by
    rw [← Real.rpow_sub hx]; congr 1; norm_num
  have hp2 : x ^ (-(1 / 8 : ℝ)) / x ^ (3 / 8 : ℝ) = x ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_sub hx]; congr 1; norm_num
  have hp3 : (x ^ (-(1 / 8 : ℝ))) ^ 2 / x ^ (3 / 8 : ℝ) = x ^ (-(5 / 8 : ℝ)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx.le, ← Real.rpow_sub hx]
    congr 1; push_cast; norm_num
  have hlead : 1 / boutrouxScale ^ 2 * (12 * Real.sqrt (x / 6) * x ^ (-(1 / 2 : ℝ))) = 1 := by
    rw [boutrouxScale_sq, Real.sqrt_div hx.le, Real.sqrt_eq_rpow x]
    have h6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
    have h6_ne : Real.sqrt 6 ≠ 0 := by positivity
    have hx_half : x ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hx]; norm_num
    calc 1 / (2 * Real.sqrt 6) * (12 * (x ^ (1 / 2 : ℝ) / Real.sqrt 6) * x ^ (-(1 / 2 : ℝ)))
      _ = (12 / (2 * (Real.sqrt 6 * Real.sqrt 6))) *
            (x ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ))) := by field_simp
      _ = 1 := by rw [h6, hx_half]; norm_num
  have hlin_eq : 1 / boutrouxScale ^ 2 *
        (-(9 / 64) * x ^ (-(5 / 2 : ℝ)) +
          12 * painleveIFormalSum σ M x * x ^ (-(1 / 2 : ℝ))) - σ =
      boutrouxLinCoeff σ M s := by
    change 1 / boutrouxScale ^ 2 *
        (-(9 / 64) * x ^ (-(5 / 2 : ℝ)) +
          12 * painleveIFormalSum σ M x * x ^ (-(1 / 2 : ℝ))) - σ =
      1 / boutrouxScale ^ 2 *
        (-(9 / 64) * x ^ (-(5 / 2 : ℝ)) +
          12 * (painleveIFormalSum σ M x - σ * Real.sqrt (x / 6)) * x ^ (-(1 / 2 : ℝ)))
    linear_combination σ * hlead
  calc 1 / (boutrouxScale ^ 2 * x ^ (3 / 8 : ℝ)) *
        (-(9 / 64) * x ^ (-(17 / 8 : ℝ)) * w₀ +
          12 * painleveIFormalSum σ M x * x ^ (-(1 / 8 : ℝ)) * w₀ +
          6 * (x ^ (-(1 / 8 : ℝ)) * w₀) ^ 2 -
          painleveIFormalResidual σ M x) - σ * w₀
    _ = (1 / boutrouxScale ^ 2 *
          (-(9 / 64) * (x ^ (-(17 / 8 : ℝ)) / x ^ (3 / 8 : ℝ)) +
            12 * painleveIFormalSum σ M x * (x ^ (-(1 / 8 : ℝ)) / x ^ (3 / 8 : ℝ))) - σ) * w₀ +
        6 / boutrouxScale ^ 2 * ((x ^ (-(1 / 8 : ℝ))) ^ 2 / x ^ (3 / 8 : ℝ)) * w₀ ^ 2 +
        -(1 / (boutrouxScale ^ 2 * x ^ (3 / 8 : ℝ))) * painleveIFormalResidual σ M x := by
      field_simp; ring
    _ = _ := by
      rw [hp1, hp2, hp3, hlin_eq]; rfl

/-- Continuity of the three Boutroux coefficient functions on $(0, \infty)$. -/
theorem continuousOn_boutrouxCoeffs (σ : ℝ) (M : ℕ) :
    ContinuousOn (boutrouxLinCoeff σ M) (Set.Ioi 0) ∧
    ContinuousOn boutrouxQuadCoeff (Set.Ioi 0) ∧
    ContinuousOn (boutrouxForcing σ M) (Set.Ioi 0) := by
  have hinv_cont : ContinuousOn boutrouxInv (Set.Ioi 0) := contDiffOn_boutrouxInv.continuousOn
  have hmaps : Set.MapsTo boutrouxInv (Set.Ioi 0) (Set.Ioi 0) := fun _ hs ↦ boutrouxInv_pos hs
  have hrpow_cont : ∀ p : ℝ, ContinuousOn (fun s : ℝ ↦ (boutrouxInv s) ^ p) (Set.Ioi 0) :=
    fun p ↦ ContinuousOn.rpow_const hinv_cont fun s hs ↦ Or.inl (boutrouxInv_pos hs).ne'
  have hsum_cont : ContinuousOn (fun s ↦ painleveIFormalSum σ M (boutrouxInv s)) (Set.Ioi 0) :=
    (contDiffOn_painleveIFormalSum σ M).continuousOn.comp hinv_cont hmaps
  have hsqrt_cont : ContinuousOn (fun s ↦ Real.sqrt (boutrouxInv s / 6)) (Set.Ioi 0) :=
    (hinv_cont.div_const 6).sqrt
  have hres_cont : ContinuousOn (fun s ↦ painleveIFormalResidual σ M (boutrouxInv s))
      (Set.Ioi 0) := by
    have hc2 : ContDiffOn ℝ 2 (painleveIFormalSum σ M) (Set.Ioi 0) :=
      (contDiffOn_painleveIFormalSum σ M).of_le le_top
    have hc1 : ContDiffOn ℝ 1 (deriv (painleveIFormalSum σ M)) (Set.Ioi 0) :=
      hc2.deriv_of_isOpen isOpen_Ioi (by norm_num)
    have hc0 : ContDiffOn ℝ 0 (deriv (deriv (painleveIFormalSum σ M))) (Set.Ioi 0) :=
      hc1.deriv_of_isOpen isOpen_Ioi (by norm_num)
    refine (hc0.continuousOn.comp hinv_cont hmaps).sub
      (((continuousOn_const.mul (hsum_cont.pow 2)).sub hinv_cont))
  refine ⟨?_, ?_, ?_⟩
  · exact continuousOn_const.mul
      ((continuousOn_const.mul (hrpow_cont _)).add
        ((continuousOn_const.mul (hsum_cont.sub (continuousOn_const.mul hsqrt_cont))).mul
          (hrpow_cont _)))
  · exact continuousOn_const.mul (hrpow_cont _)
  · refine (ContinuousOn.neg
        (continuousOn_const.div (continuousOn_const.mul (hrpow_cont _)) ?_)).mul
      hres_cont
    intro s hs
    exact mul_ne_zero (sq_pos_of_pos boutrouxScale_pos).ne'
      (Real.rpow_pos_of_pos (boutrouxInv_pos hs) _).ne'

/-- Explicit inverse-$s$ power bounds on `boutrouxLinCoeff`, `boutrouxQuadCoeff`, and
`boutrouxForcing` for all $s \ge \max(1, \mathrm{boutrouxVar}(1))$ when $\sigma^2 = 1$. -/
theorem exists_boutrouxCoeff_bounds {σ : ℝ} (hσ : σ ^ 2 = 1) (M : ℕ) :
    ∃ (C_q C_β C_f : ℝ), 0 < C_q ∧ 0 < C_β ∧ 0 < C_f ∧
      ∀ s : ℝ, max 1 (boutrouxVar 1) ≤ s →
        |boutrouxLinCoeff σ M s| ≤ C_q * s ^ (-2 : ℝ) ∧
        |boutrouxQuadCoeff s| ≤ C_β * s ^ (-(1 / 2 : ℝ)) ∧
        |boutrouxForcing σ M s| ≤ C_f * s ^ (-(2 * (M : ℝ) + 3 / 2)) := by
  obtain ⟨C_res, hCres_pos, hCres⟩ := exists_abs_painleveIFormalResidual_le hσ M
  obtain ⟨D_tail, hDtail_nonneg, hDtail⟩ := exists_abs_painleveIFormalTail_le σ M
  let κ : ℝ := 5 / (4 * boutrouxScale)
  have hκ_pos : 0 < κ := by dsimp [κ]; have := boutrouxScale_pos; positivity
  have hrpow_inv : ∀ (s : ℝ), 0 < s → ∀ p : ℝ,
      (boutrouxInv s) ^ p = κ ^ (4 / 5 * p) * s ^ (4 / 5 * p) := by
    intro s hs p
    rw [boutrouxInv_def, ← Real.rpow_mul (by positivity : 0 ≤ κ * s),
      Real.mul_rpow hκ_pos.le hs.le]
  let C_q : ℝ := 1 / boutrouxScale ^ 2 *
    (9 / 64 * κ ^ (-2 : ℝ) + 12 * D_tail * κ ^ (-2 : ℝ)) + 1
  let C_β : ℝ := 6 / boutrouxScale ^ 2 * κ ^ (-(1 / 2 : ℝ)) + 1
  let C_f : ℝ := 1 / boutrouxScale ^ 2 * C_res * κ ^ (-(2 * (M : ℝ) + 3 / 2)) + 1
  have hb_pos : 0 < boutrouxScale ^ 2 := sq_pos_of_pos boutrouxScale_pos
  have hCq_pos : 0 < C_q := by
    dsimp [C_q]
    have hκ2 : 0 ≤ κ ^ (-2 : ℝ) := Real.rpow_nonneg hκ_pos.le _
    have hterm1 : 0 ≤ 9 / 64 * κ ^ (-2 : ℝ) := mul_nonneg (by norm_num) hκ2
    have hterm2 : 0 ≤ 12 * D_tail * κ ^ (-2 : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) hDtail_nonneg) hκ2
    have hnum : 0 ≤ 9 / 64 * κ ^ (-2 : ℝ) + 12 * D_tail * κ ^ (-2 : ℝ) :=
      add_nonneg hterm1 hterm2
    have hprod : 0 ≤ 1 / boutrouxScale ^ 2 *
        (9 / 64 * κ ^ (-2 : ℝ) + 12 * D_tail * κ ^ (-2 : ℝ)) :=
      mul_nonneg (one_div_nonneg.mpr hb_pos.le) hnum
    linarith
  refine ⟨C_q, C_β, C_f, hCq_pos, by dsimp [C_β]; positivity,
    by dsimp [C_f]; positivity, fun s hs ↦ ?_⟩
  have hs1 : 1 ≤ s := (le_max_left _ _).trans hs
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  have hx1 : 1 ≤ boutrouxInv s := by
    have hv : boutrouxVar 1 ≤ s := (le_max_right _ _).trans hs
    rcases eq_or_lt_of_le hv with rfl | hlt
    · rw [boutrouxInv_boutrouxVar zero_le_one]
    · rw [← boutrouxInv_boutrouxVar zero_le_one]
      rw [boutrouxInv_def, boutrouxInv_def]
      have hb1_pos : 0 < boutrouxVar 1 := boutrouxVar_pos zero_lt_one
      exact (Real.rpow_lt_rpow (mul_pos hκ_pos hb1_pos).le
        (mul_lt_mul_of_pos_left hlt hκ_pos) (by norm_num)).le
  have hx_pos : 0 < boutrouxInv s := lt_of_lt_of_le zero_lt_one hx1
  refine ⟨?_, ?_, ?_⟩
  · dsimp [boutrouxLinCoeff]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / boutrouxScale ^ 2)]
    have htail := hDtail (boutrouxInv s) hx1
    have h1 : |-(9 / 64) * (boutrouxInv s) ^ (-(5 / 2 : ℝ)) +
          12 * (painleveIFormalSum σ M (boutrouxInv s) - σ * Real.sqrt (boutrouxInv s / 6)) *
            (boutrouxInv s) ^ (-(1 / 2 : ℝ))| ≤
        (9 / 64 + 12 * D_tail) * (boutrouxInv s) ^ (-(5 / 2 : ℝ)) := by
      have hp_mul : (boutrouxInv s) ^ (-2 : ℝ) * (boutrouxInv s) ^ (-(1 / 2 : ℝ)) =
          (boutrouxInv s) ^ (-(5 / 2 : ℝ)) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      calc |-(9 / 64) * (boutrouxInv s) ^ (-(5 / 2 : ℝ)) +
              12 * (painleveIFormalSum σ M (boutrouxInv s) - σ * Real.sqrt (boutrouxInv s / 6)) *
                (boutrouxInv s) ^ (-(1 / 2 : ℝ))|
        _ ≤ 9 / 64 * (boutrouxInv s) ^ (-(5 / 2 : ℝ)) +
              12 * |painleveIFormalSum σ M (boutrouxInv s) - σ * Real.sqrt (boutrouxInv s / 6)| *
                (boutrouxInv s) ^ (-(1 / 2 : ℝ)) := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_neg, abs_of_pos (by norm_num),
              abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
          · rw [abs_mul, abs_mul, abs_of_pos (by norm_num),
              abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
        _ ≤ 9 / 64 * (boutrouxInv s) ^ (-(5 / 2 : ℝ)) +
              12 * (D_tail * (boutrouxInv s) ^ (-2 : ℝ)) *
                (boutrouxInv s) ^ (-(1 / 2 : ℝ)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left htail (by norm_num)) (Real.rpow_nonneg hx_pos.le _))
        _ = (9 / 64 + 12 * D_tail) * (boutrouxInv s) ^ (-(5 / 2 : ℝ)) := by
          linear_combination 12 * D_tail * hp_mul
    have hrp := hrpow_inv s hs_pos (-(5 / 2 : ℝ))
    rw [show (4 / 5 : ℝ) * -(5 / 2 : ℝ) = -2 by norm_num] at hrp
    have hs_rpow : 0 < s ^ (-2 : ℝ) := Real.rpow_pos_of_pos hs_pos _
    calc 1 / boutrouxScale ^ 2 * |-(9 / 64) * (boutrouxInv s) ^ (-(5 / 2 : ℝ)) +
            12 * (painleveIFormalSum σ M (boutrouxInv s) - σ * Real.sqrt (boutrouxInv s / 6)) *
              (boutrouxInv s) ^ (-(1 / 2 : ℝ))|
      _ ≤ 1 / boutrouxScale ^ 2 * ((9 / 64 + 12 * D_tail) * (κ ^ (-2 : ℝ) * s ^ (-2 : ℝ))) := by
        rw [← hrp]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ C_q * s ^ (-2 : ℝ) := by dsimp [C_q]; nlinarith
  · dsimp [boutrouxQuadCoeff]
    have hrp := hrpow_inv s hs_pos (-(5 / 8 : ℝ))
    rw [show (4 / 5 : ℝ) * -(5 / 8 : ℝ) = -(1 / 2 : ℝ) by norm_num] at hrp
    rw [hrp, abs_mul, abs_of_pos (by positivity),
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos hκ_pos _) (Real.rpow_pos_of_pos hs_pos _))]
    have hs_rpow : 0 < s ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hs_pos _
    dsimp [C_β]; nlinarith
  · dsimp [boutrouxForcing]
    have hden_pos : 0 < boutrouxScale ^ 2 * (boutrouxInv s) ^ (3 / 8 : ℝ) :=
      mul_pos hb_pos (Real.rpow_pos_of_pos hx_pos _)
    rw [abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hden_pos)]
    have hres := hCres (boutrouxInv s) hx1
    have hp_comb : 1 / (boutrouxScale ^ 2 * (boutrouxInv s) ^ (3 / 8 : ℝ)) *
          (C_res * (boutrouxInv s) ^ (-((5 * (M : ℝ) + 3) / 2))) =
        1 / boutrouxScale ^ 2 * C_res *
          (boutrouxInv s) ^ (-(3 / 8 + (5 * (M : ℝ) + 3) / 2)) := by
      have hx38_ne : (boutrouxInv s) ^ (3 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
      have hb_ne : boutrouxScale ^ 2 ≠ 0 := hb_pos.ne'
      have hr_sub : (boutrouxInv s) ^ (-((5 * (M : ℝ) + 3) / 2)) / (boutrouxInv s) ^ (3 / 8 : ℝ) =
          (boutrouxInv s) ^ (-(3 / 8 + (5 * (M : ℝ) + 3) / 2)) := by
        rw [← Real.rpow_sub hx_pos]; congr 1; ring
      calc 1 / (boutrouxScale ^ 2 * (boutrouxInv s) ^ (3 / 8 : ℝ)) *
            (C_res * (boutrouxInv s) ^ (-((5 * (M : ℝ) + 3) / 2)))
        _ = 1 / boutrouxScale ^ 2 * C_res *
              ((boutrouxInv s) ^ (-((5 * (M : ℝ) + 3) / 2)) / (boutrouxInv s) ^ (3 / 8 : ℝ)) := by
          field_simp
        _ = _ := by rw [hr_sub]
    have hrp := hrpow_inv s hs_pos (-(3 / 8 + (5 * (M : ℝ) + 3) / 2))
    rw [show (4 / 5 : ℝ) * -(3 / 8 + (5 * (M : ℝ) + 3) / 2) = -(2 * (M : ℝ) + 3 / 2) by ring]
      at hrp
    have hs_rpow : 0 < s ^ (-(2 * (M : ℝ) + 3 / 2)) := Real.rpow_pos_of_pos hs_pos _
    calc 1 / (boutrouxScale ^ 2 * (boutrouxInv s) ^ (3 / 8 : ℝ)) *
          |painleveIFormalResidual σ M (boutrouxInv s)|
      _ ≤ 1 / (boutrouxScale ^ 2 * (boutrouxInv s) ^ (3 / 8 : ℝ)) *
          (C_res * (boutrouxInv s) ^ (-((5 * (M : ℝ) + 3) / 2))) :=
        mul_le_mul_of_nonneg_left hres (by positivity)
      _ = 1 / boutrouxScale ^ 2 * C_res *
          (κ ^ (-(2 * (M : ℝ) + 3 / 2)) * s ^ (-(2 * (M : ℝ) + 3 / 2))) := by
        rw [hp_comb, hrp]
      _ ≤ C_f * s ^ (-(2 * (M : ℝ) + 3 / 2)) := by dsimp [C_f]; nlinarith

/-- **$C^2$ Boutroux pullback theorem:** if $S > 0$ and $w \in C^2((S, \infty))$ solves
$w''(s) = \sigma w(s) + G_M^\sigma(s, w(s))$ on $(S, \infty)$, then
$y(x) = Y_M^\sigma(x) + x^{-1/8} w(s(x))$ is a classical $C^2$ Painlevé I solution on
$(\mathrm{boutrouxInv}(S), \infty)$. -/
theorem isPainleveIOn_of_boutrouxEq {σ : ℝ} {M : ℕ} {S : ℝ} (hS : 0 < S) {w : ℝ → ℝ}
    (hw_c2 : ContDiffOn ℝ 2 w (Set.Ioi S))
    (hw_ode : ∀ s > S, deriv (deriv w) s = σ * w s + boutrouxNonlinearRHS σ M s (w s)) :
    IsPainleveIOn
      (fun x : ℝ ↦ painleveIFormalSum σ M x + x ^ (-(1 / 8 : ℝ)) * w (boutrouxVar x))
      (Set.Ioi (boutrouxInv S)) := by
  let x₀ := boutrouxInv S
  have hx₀_pos : 0 < x₀ := boutrouxInv_pos hS
  have hsub_pos : Set.Ioi x₀ ⊆ Set.Ioi 0 := fun x hx ↦ hx₀_pos.trans hx
  have hmaps_S : Set.MapsTo boutrouxVar (Set.Ioi x₀) (Set.Ioi S) := fun x hx ↦ by
    have := boutrouxVar_lt_boutrouxVar hx₀_pos.le hx
    rwa [boutrouxVar_boutrouxInv hS.le] at this
  let r : ℝ → ℝ := fun x ↦ x ^ (-(1 / 8 : ℝ)) * w (boutrouxVar x)
  have hr_c2 : ContDiffOn ℝ 2 r (Set.Ioi x₀) := by
    have hrpow : ContDiffOn ℝ 2 (fun x : ℝ ↦ x ^ (-(1 / 8 : ℝ))) (Set.Ioi x₀) := fun x hx ↦
      (ContDiffAt.rpow_const_of_ne contDiffAt_id (hx₀_pos.trans hx).ne').contDiffWithinAt
    exact hrpow.mul (hw_c2.comp (contDiffOn_boutrouxVar.mono hsub_pos |>.of_le le_top) hmaps_S)
  have hy_c2 : ContDiffOn ℝ 2 (fun x ↦ painleveIFormalSum σ M x + r x) (Set.Ioi x₀) :=
    ((contDiffOn_painleveIFormalSum σ M).mono hsub_pos |>.of_le le_top).add hr_c2
  rw [isPainleveIOn_iff]
  refine ⟨isOpen_Ioi, hy_c2, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := hx₀_pos.trans hx
  have hr_d1 : ∀ z > x₀, HasDerivAt r
      (-(1 / 8) * z ^ (-(9 / 8 : ℝ)) * w (boutrouxVar z) +
        boutrouxScale * z ^ (1 / 8 : ℝ) * deriv w (boutrouxVar z)) z := by
    intro z hz
    have hz_pos : 0 < z := hx₀_pos.trans hz
    have hsz : S < boutrouxVar z := hmaps_S hz
    have hdw : DifferentiableAt ℝ w (boutrouxVar z) :=
      (hw_c2.contDiffAt (isOpen_Ioi.mem_nhds hsz)).differentiableAt (by norm_num)
    have h1 := Real.hasDerivAt_rpow_const (x := z) (p := -(1 / 8 : ℝ)) (Or.inl hz_pos.ne')
    have h2 := hdw.hasDerivAt.comp z (hasDerivAt_boutrouxVar hz_pos)
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [Function.comp_apply]
    have hexp : z ^ (-(1 / 8 : ℝ)) * z ^ (1 / 4 : ℝ) = z ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_add hz_pos]; norm_num
    rw [show -(1 / 8 : ℝ) - 1 = -(9 / 8 : ℝ) by norm_num]
    linear_combination boutrouxScale * deriv w (boutrouxVar z) * hexp
  have hr_d2 : HasDerivAt (deriv r)
      (9 / 64 * x ^ (-(17 / 8 : ℝ)) * w (boutrouxVar x) +
        boutrouxScale ^ 2 * x ^ (3 / 8 : ℝ) * deriv (deriv w) (boutrouxVar x)) x := by
    have hsx : S < boutrouxVar x := hmaps_S hx
    have hdw : DifferentiableAt ℝ w (boutrouxVar x) :=
      (hw_c2.contDiffAt (isOpen_Ioi.mem_nhds hsx)).differentiableAt (by norm_num)
    have hdw' : DifferentiableAt ℝ (deriv w) (boutrouxVar x) :=
      ((hw_c2.deriv_of_isOpen isOpen_Ioi (by norm_num)).contDiffAt
        (isOpen_Ioi.mem_nhds hsx)).differentiableAt one_ne_zero
    have heq_dr : deriv r =ᶠ[𝓝 x] fun z ↦
        -(1 / 8) * z ^ (-(9 / 8 : ℝ)) * w (boutrouxVar z) +
          boutrouxScale * z ^ (1 / 8 : ℝ) * deriv w (boutrouxVar z) := by
      filter_upwards [Ioi_mem_nhds hx] with z hz
      exact (hr_d1 z hz).deriv
    have hterm1 := ((Real.hasDerivAt_rpow_const (x := x) (p := -(9 / 8 : ℝ))
      (Or.inl hx_pos.ne')).const_mul (-(1 / 8 : ℝ))).mul
        (hdw.hasDerivAt.comp x (hasDerivAt_boutrouxVar hx_pos))
    have hterm2 := ((Real.hasDerivAt_rpow_const (x := x) (p := (1 / 8 : ℝ))
      (Or.inl hx_pos.ne')).const_mul boutrouxScale).mul
        (hdw'.hasDerivAt.comp x (hasDerivAt_boutrouxVar hx_pos))
    refine ((hterm1.add hterm2).congr_of_eventuallyEq heq_dr).congr_deriv ?_
    dsimp only [Function.comp_apply]
    have hexp1 : x ^ (-(9 / 8 : ℝ)) * x ^ (1 / 4 : ℝ) = x ^ (-(7 / 8 : ℝ)) := by
      rw [← Real.rpow_add hx_pos]; norm_num
    have hexp2 : x ^ (1 / 8 : ℝ) * x ^ (1 / 4 : ℝ) = x ^ (3 / 8 : ℝ) := by
      rw [← Real.rpow_add hx_pos]; norm_num
    rw [show -(9 / 8 : ℝ) - 1 = -(17 / 8 : ℝ) by norm_num,
      show (1 / 8 : ℝ) - 1 = -(7 / 8 : ℝ) by norm_num]
    linear_combination
      -(1 / 8) * boutrouxScale * deriv w (boutrouxVar x) * hexp1 +
        boutrouxScale ^ 2 * deriv (deriv w) (boutrouxVar x) * hexp2
  have hy_d1 : deriv (fun z ↦ painleveIFormalSum σ M z + r z) =ᶠ[𝓝 x]
      fun z ↦ deriv (painleveIFormalSum σ M) z + deriv r z := by
    filter_upwards [Ioi_mem_nhds hx] with z hz
    have hz_pos : 0 < z := hx₀_pos.trans hz
    exact deriv_add (hasDerivAt_painleveIFormalSum σ M hz_pos).differentiableAt
      (hr_d1 z hz).differentiableAt
  have hd_sum : DifferentiableAt ℝ (deriv (painleveIFormalSum σ M)) x :=
    (((contDiffOn_painleveIFormalSum σ M).deriv_of_isOpen isOpen_Ioi le_top).contDiffAt
      (isOpen_Ioi.mem_nhds hx_pos)).differentiableAt one_ne_zero
  have hy_d2 := ((hd_sum.hasDerivAt.add hr_d2).congr_of_eventuallyEq hy_d1).deriv
  change deriv (deriv (fun z ↦ painleveIFormalSum σ M z + r z)) x =
    6 * (painleveIFormalSum σ M x + r x) ^ 2 - x
  rw [hy_d2, hw_ode (boutrouxVar x) (hmaps_S hx)]
  dsimp [boutrouxNonlinearRHS]
  rw [boutrouxInv_boutrouxVar hx_pos.le]
  have hb_ne : boutrouxScale ^ 2 * x ^ (3 / 8 : ℝ) ≠ 0 :=
    mul_ne_zero (sq_pos_of_pos boutrouxScale_pos).ne' (Real.rpow_pos_of_pos hx_pos _).ne'
  have hcanc : ∀ A : ℝ,
      boutrouxScale ^ 2 * x ^ (3 / 8 : ℝ) *
        (σ * w (boutrouxVar x) +
          (1 / (boutrouxScale ^ 2 * x ^ (3 / 8 : ℝ)) * A - σ * w (boutrouxVar x))) = A := by
    intro A
    rw [add_sub_cancel, ← mul_assoc, mul_one_div_cancel hb_ne, one_mul]
  rw [hcanc, painleveIFormalResidual_def]
  have hr_def : r x = x ^ (-(1 / 8 : ℝ)) * w (boutrouxVar x) := rfl
  rw [hr_def]
  ring

end BoutrouxCoordinates

end ODE

end
