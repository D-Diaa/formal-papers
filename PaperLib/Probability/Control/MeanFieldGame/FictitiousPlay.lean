module

public import PaperLib.Probability.Control.MeanFieldGame.Entropic

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Hadikhanloo–Silva Fictitious Play for Entropy-Regularized Markov Mean Field Games

Reusable Cesàro fictitious-play theory on top of
`PaperLib.Probability.Control.MeanFieldGame.Entropic` for finite-horizon, discrete-time,
entropy-regularized Markov Mean Field Games (MFGs):
- **Cesàro Iterates**: `PaperLib.ProbabilityTheory.fictitiousPlayAvg`,
  `PaperLib.ProbabilityTheory.fictitiousPlayOneIndexedAvg`,
  `PaperLib.ProbabilityTheory.fictitiousPlayBR`, discrete-flow preservation, Cesàro sum identity,
  and step-size bounds (`1 / (n + 2)` and $L^1$ `2 / (n + 2)`).
- **Normalized $L^1$ Residual**: `PaperLib.ProbabilityTheory.flowL1Residual`, nonnegativity, exact
  zero characterization (`= 0 ↔ br M = M`), uniform bound `≤ 2`, and continuity on
  `{M | IsDiscreteFlow M}`.
- **Hellinger–Pinsker & Forward-Flow Stability**: `(√x - 1)^2 ≤ klFun x`, finite-simplex
  Hellinger–Pinsker, perspective entropy convexity, and telescoping $L^1$ forward-flow stability.
- **Hadikhanloo–Silva Convergence**: unconditional convergence of `flowL1Residual`,
  `fictitiousPlayAvg`, `fictitiousPlayOneIndexedAvg`, and `fictitiousPlayBR` for separable
  Lasry–Lions monotone $L^1$-Lipschitz couplings at `0 < ε`, plus specialization to symmetric PSD
  bilinear kernel couplings with $O(1/n)$ decay `quadraticLyapunov_fictitiousPlayAvg_le`.

Finite-time stopping, guarded loop trace semantics, multi-stage warm-start guarantees, and
concrete `Fin 2` witnesses live in `PaperLib.Probability.Control.MeanFieldGame.WarmStart`.

## Main declarations

- `PaperLib.ProbabilityTheory.fictitiousPlayAvg`,
  `PaperLib.ProbabilityTheory.fictitiousPlayOneIndexedAvg`,
  `PaperLib.ProbabilityTheory.fictitiousPlayBR`,
  `PaperLib.ProbabilityTheory.fictitiousPlayAvg_eq_sum`,
  `PaperLib.ProbabilityTheory.isDiscreteFlow_fictitiousPlayAvg`,
  `PaperLib.ProbabilityTheory.abs_fictitiousPlayAvg_succ_sub_le`,
  `PaperLib.ProbabilityTheory.sum_abs_fictitiousPlayAvg_succ_sub_le`,
  `PaperLib.ProbabilityTheory.tendsto_fictitiousPlayAvg_succ_sub`.
- `PaperLib.ProbabilityTheory.flowL1Residual`, `PaperLib.ProbabilityTheory.flowL1Residual_nonneg`,
  `PaperLib.ProbabilityTheory.flowL1Residual_eq_zero_iff`,
  `PaperLib.ProbabilityTheory.flowL1Residual_le_two`,
  `PaperLib.ProbabilityTheory.continuousOn_flowL1Residual`,
  `PaperLib.ProbabilityTheory.tendsto_flowL1Residual_zero_of_tendsto`.
- `PaperLib.ProbabilityTheory.sq_sqrt_sub_one_le_klFun`,
  `PaperLib.ProbabilityTheory.sq_sum_abs_sub_le_four_mul_discreteKLDivergence`,
  `PaperLib.ProbabilityTheory.weighted_discreteNegEntropy_le`,
  `PaperLib.ProbabilityTheory.sum_abs_markovForwardFlow_sub_le_sqrt_kl`.
- `PaperLib.ProbabilityTheory.tendsto_flowL1Residual_markovEntropicBestResponse`,
  `PaperLib.ProbabilityTheory.tendsto_fictitiousPlayAvg_markovEntropicBestResponse`,
  `PaperLib.ProbabilityTheory.tendsto_fictitiousPlayOneIndexedAvg_markovEntropicBestResponse`,
  `PaperLib.ProbabilityTheory.tendsto_fictitiousPlayBR_markovEntropicBestResponse`.
- `PaperLib.ProbabilityTheory.kernelQuadraticEnergy`,
  `PaperLib.ProbabilityTheory.quadraticLyapunov_fictitiousPlayAvg_le`,
  `PaperLib.ProbabilityTheory.tendsto_flowL1Residual_of_symmPSDKernel`,
  `PaperLib.ProbabilityTheory.tendsto_fictitiousPlayAvg_of_symmPSDKernel`,
  `PaperLib.ProbabilityTheory.tendsto_fictitiousPlayOneIndexedAvg_of_symmPSDKernel`,
  `PaperLib.ProbabilityTheory.tendsto_fictitiousPlayBR_of_symmPSDKernel`.

## References

- P. Cardaliaguet and S. Hadikhanloo, *Learning in mean field games: the fictitious play*,
  ESAIM: Control, Optimisation and Calculus of Variations **23** (2017), no. 2, 569–591.
- S. Hadikhanloo and F. J. Silva, *Finite mean field games: fictitious play and convergence to a
  first order continuous mean field game*, Journal de Mathématiques Pures et Appliquées **132**
  (2019), 369–397.
- D. A. Gomes, J. Mohr, and R. R. Souza, *Discrete time, finite state space mean field games*,
  Journal de Mathématiques Pures et Appliquées **93** (2010), no. 3, 308–328 (2009).
- J.-M. Lasry and P.-L. Lions, *Mean field games*, Japanese Journal of Mathematics **2** (2007),
  no. 1, 229–260.
- B. Anahtarci, C. D. Kariksiz, and N. Saldi, *Q-learning in regularized mean-field games*,
  Dynamic Games and Applications **13** (2023), 89–117 (2022).
-/

public section

namespace PaperLib.ProbabilityTheory

open Filter
open scoped Topology

/-! ### Cesàro Fictitious-Play Iterates -/

section CesaroIterates

variable {N : ℕ} {S : Fin (N + 1) → Type*}

/-- Zero-indexed Cesàro fictitious-play average sequence starting at `M₀bar`:
`M̄⁰ = M₀bar` and `M̄ⁿ⁺¹ = ((n + 1) / (n + 2)) • M̄ⁿ + (1 / (n + 2)) • br (M̄ⁿ)`. -/
noncomputable def fictitiousPlayAvg (br : DiscreteFlow S → DiscreteFlow S)
    (M₀bar : DiscreteFlow S) : ℕ → DiscreteFlow S
  | 0 => M₀bar
  | n + 1 =>
    let cur := fictitiousPlayAvg br M₀bar n
    ((n + 1 : ℝ) / (n + 2 : ℝ)) • cur + (1 / (n + 2 : ℝ)) • br cur

@[simp, grind =]
lemma fictitiousPlayAvg_zero (br : DiscreteFlow S → DiscreteFlow S) (M₀bar : DiscreteFlow S) :
    fictitiousPlayAvg br M₀bar 0 = M₀bar := by rfl

lemma fictitiousPlayAvg_succ (br : DiscreteFlow S → DiscreteFlow S) (M₀bar : DiscreteFlow S)
    (n : ℕ) : fictitiousPlayAvg br M₀bar (n + 1) =
      ((n + 1 : ℝ) / (n + 2 : ℝ)) • fictitiousPlayAvg br M₀bar n +
        (1 / (n + 2 : ℝ)) • br (fictitiousPlayAvg br M₀bar n) := by rfl

lemma fictitiousPlayAvg_def (br : DiscreteFlow S → DiscreteFlow S) (M₀bar : DiscreteFlow S)
    (n : ℕ) : fictitiousPlayAvg br M₀bar n = match n with
      | 0 => M₀bar
      | m + 1 => ((m + 1 : ℝ) / (m + 2 : ℝ)) • fictitiousPlayAvg br M₀bar m +
          (1 / (m + 2 : ℝ)) • br (fictitiousPlayAvg br M₀bar m) := by cases n <;> rfl

lemma fictitiousPlayAvg_succ_apply (br : DiscreteFlow S → DiscreteFlow S) (M₀bar : DiscreteFlow S)
    (n : ℕ) (t : Fin (N + 1)) (x : S t) :
    fictitiousPlayAvg br M₀bar (n + 1) t x =
      ((n + 1 : ℝ) / (n + 2 : ℝ)) * fictitiousPlayAvg br M₀bar n t x +
        (1 / (n + 2 : ℝ)) * br (fictitiousPlayAvg br M₀bar n) t x := by rfl

/-- Best-response flow `br (M̄ⁿ)` evaluated along the zero-indexed Cesàro fictitious-play
sequence. -/
noncomputable def fictitiousPlayBR (br : DiscreteFlow S → DiscreteFlow S)
    (M₀bar : DiscreteFlow S) (n : ℕ) : DiscreteFlow S := br (fictitiousPlayAvg br M₀bar n)

lemma fictitiousPlayBR_def (br : DiscreteFlow S → DiscreteFlow S) (M₀bar : DiscreteFlow S)
    (n : ℕ) : fictitiousPlayBR br M₀bar n = br (fictitiousPlayAvg br M₀bar n) := by rfl

/-- One-indexed Cesàro fictitious-play average matching Algorithm 1:
`M̄¹ = M₀bar`, `M̄ⁿ⁺¹ = (n / (n + 1)) • M̄ⁿ + (1 / (n + 1)) • br (M̄ⁿ)` for `n ≥ 1`,
and `M̄⁰ = M₀bar`. -/
noncomputable def fictitiousPlayOneIndexedAvg (br : DiscreteFlow S → DiscreteFlow S)
    (M₀bar : DiscreteFlow S) : ℕ → DiscreteFlow S
  | 0 => M₀bar
  | n + 1 => fictitiousPlayAvg br M₀bar n

@[simp, grind =]
lemma fictitiousPlayOneIndexedAvg_zero (br : DiscreteFlow S → DiscreteFlow S)
    (M₀bar : DiscreteFlow S) : fictitiousPlayOneIndexedAvg br M₀bar 0 = M₀bar := by rfl

@[simp, grind =]
lemma fictitiousPlayOneIndexedAvg_one (br : DiscreteFlow S → DiscreteFlow S)
    (M₀bar : DiscreteFlow S) : fictitiousPlayOneIndexedAvg br M₀bar 1 = M₀bar := by rfl

lemma fictitiousPlayOneIndexedAvg_succ (br : DiscreteFlow S → DiscreteFlow S)
    (M₀bar : DiscreteFlow S) (n : ℕ) :
    fictitiousPlayOneIndexedAvg br M₀bar (n + 1) = fictitiousPlayAvg br M₀bar n := by rfl

lemma fictitiousPlayOneIndexedAvg_def (br : DiscreteFlow S → DiscreteFlow S)
    (M₀bar : DiscreteFlow S) (n : ℕ) :
    fictitiousPlayOneIndexedAvg br M₀bar n =
      match n with | 0 => M₀bar | m + 1 => fictitiousPlayAvg br M₀bar m := by cases n <;> rfl

/-- For `1 ≤ n`, `fictitiousPlayOneIndexedAvg` satisfies the one-indexed recursion
`M̄ⁿ⁺¹ = (n / (n + 1)) • M̄ⁿ + (1 / (n + 1)) • br (M̄ⁿ)`. -/
theorem fictitiousPlayOneIndexedAvg_add_one_of_one_le (br : DiscreteFlow S → DiscreteFlow S)
    (M₀bar : DiscreteFlow S) {n : ℕ} (hn : 1 ≤ n) :
    fictitiousPlayOneIndexedAvg br M₀bar (n + 1) =
      ((n : ℝ) / (n + 1 : ℝ)) • fictitiousPlayOneIndexedAvg br M₀bar n +
        (1 / (n + 1 : ℝ)) • br (fictitiousPlayOneIndexedAvg br M₀bar n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [fictitiousPlayOneIndexedAvg_succ, fictitiousPlayOneIndexedAvg_succ, fictitiousPlayAvg_succ,
    show ((m.succ : ℝ) + 1) = (m : ℝ) + 2 by push_cast; ring,
    show (m.succ : ℝ) = (m : ℝ) + 1 by push_cast; ring]

/-- Exact Cesàro sum identity: `M̄ⁿ = (1 / (n + 1)) * (M₀bar + ∑_{k < n} br (M̄ᵏ))`. -/
theorem fictitiousPlayAvg_eq_sum (br : DiscreteFlow S → DiscreteFlow S) (M₀bar : DiscreteFlow S)
    (n : ℕ) (t : Fin (N + 1)) (x : S t) :
    fictitiousPlayAvg br M₀bar n t x = (1 / (n + 1 : ℝ)) *
      (M₀bar t x + ∑ k ∈ Finset.range n, fictitiousPlayBR br M₀bar k t x) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [fictitiousPlayAvg_succ_apply, ih, Finset.sum_range_succ, fictitiousPlayBR_def,
      show ((k + 1 : ℕ) + 1 : ℝ) = (k : ℝ) + 2 by push_cast; ring]
    field_simp [(by positivity : (k + 1 : ℝ) ≠ 0)]; ring

/-- Step difference identity `M̄ⁿ⁺¹ t x - M̄ⁿ t x = (1 / (n + 2)) * (br (M̄ⁿ) t x - M̄ⁿ t x)`. -/
theorem fictitiousPlayAvg_succ_sub_eq (br : DiscreteFlow S → DiscreteFlow S)
    (M₀bar : DiscreteFlow S) (n : ℕ) (t : Fin (N + 1)) (x : S t) :
    fictitiousPlayAvg br M₀bar (n + 1) t x - fictitiousPlayAvg br M₀bar n t x =
      (1 / (n + 2 : ℝ)) *
        (br (fictitiousPlayAvg br M₀bar n) t x - fictitiousPlayAvg br M₀bar n t x) := by
  rw [fictitiousPlayAvg_succ_apply]; field_simp [(by positivity : (n : ℝ) + 2 ≠ 0)]; ring

/-- If `M₀bar` is a fixed point of `br`, then all Cesàro iterates equal `M₀bar`. -/
theorem fictitiousPlayAvg_of_fixedPt {br : DiscreteFlow S → DiscreteFlow S}
    {M₀bar : DiscreteFlow S} (hfix : br M₀bar = M₀bar) (n : ℕ) :
    fictitiousPlayAvg br M₀bar n = M₀bar := by
  induction n with
  | zero => rfl
  | succ k ih =>
    funext t x; rw [fictitiousPlayAvg_succ_apply, ih, hfix]
    field_simp [(by positivity : (k : ℝ) + 2 ≠ 0)]; ring

section Flows

variable [∀ t, Fintype (S t)]

/-- `fictitiousPlayAvg` preserves `IsDiscreteFlow` whenever `br` maps admissible flows to
admissible flows. -/
theorem isDiscreteFlow_fictitiousPlayAvg {br : DiscreteFlow S → DiscreteFlow S}
    (hbr : ∀ M, IsDiscreteFlow M → IsDiscreteFlow (br M))
    {M₀bar : DiscreteFlow S} (hM₀ : IsDiscreteFlow M₀bar) (n : ℕ) :
    IsDiscreteFlow (fictitiousPlayAvg br M₀bar n) := by
  induction n with
  | zero => exact hM₀
  | succ k ih =>
    rw [fictitiousPlayAvg_succ]
    refine convex_isDiscreteFlow S ih (hbr _ ih) (by positivity) (by positivity) ?_
    field_simp [(by positivity : (k : ℝ) + 2 ≠ 0)]; ring

/-- `fictitiousPlayOneIndexedAvg` preserves `IsDiscreteFlow`. -/
theorem isDiscreteFlow_fictitiousPlayOneIndexedAvg {br : DiscreteFlow S → DiscreteFlow S}
    (hbr : ∀ M, IsDiscreteFlow M → IsDiscreteFlow (br M))
    {M₀bar : DiscreteFlow S} (hM₀ : IsDiscreteFlow M₀bar) (n : ℕ) :
    IsDiscreteFlow (fictitiousPlayOneIndexedAvg br M₀bar n) := by
  cases n with | zero => exact hM₀ | succ k => exact isDiscreteFlow_fictitiousPlayAvg hbr hM₀ k

/-- `fictitiousPlayBR` preserves `IsDiscreteFlow`. -/
theorem isDiscreteFlow_fictitiousPlayBR {br : DiscreteFlow S → DiscreteFlow S}
    (hbr : ∀ M, IsDiscreteFlow M → IsDiscreteFlow (br M))
    {M₀bar : DiscreteFlow S} (hM₀ : IsDiscreteFlow M₀bar) (n : ℕ) :
    IsDiscreteFlow (fictitiousPlayBR br M₀bar n) :=
  hbr _ (isDiscreteFlow_fictitiousPlayAvg hbr hM₀ n)

/-- Coordinatewise incremental bound `|M̄ⁿ⁺¹ t x - M̄ⁿ t x| ≤ 1 / (n + 2)` on `IsDiscreteFlow`. -/
theorem abs_fictitiousPlayAvg_succ_sub_le {br : DiscreteFlow S → DiscreteFlow S}
    (hbr : ∀ M, IsDiscreteFlow M → IsDiscreteFlow (br M))
    {M₀bar : DiscreteFlow S} (hM₀ : IsDiscreteFlow M₀bar) (n : ℕ) (t : Fin (N + 1)) (x : S t) :
    |fictitiousPlayAvg br M₀bar (n + 1) t x - fictitiousPlayAvg br M₀bar n t x| ≤
      1 / (n + 2 : ℝ) := by
  have hcur := isDiscreteFlow_fictitiousPlayAvg hbr hM₀ n
  have h1 := mem_Icc_of_mem_discreteSimplex (isDiscreteFlow_iff.mp (hbr _ hcur) t) x
  have h2 := mem_Icc_of_mem_discreteSimplex (isDiscreteFlow_iff.mp hcur t) x
  rw [fictitiousPlayAvg_succ_sub_eq, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (n + 2 : ℝ))]
  exact (mul_le_mul_of_nonneg_left
    (abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩)
    (by positivity)).trans_eq (mul_one _)

private lemma sum_abs_sub_le_two_of_mem_discreteSimplex {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : p ∈ discreteSimplex α) (hq : q ∈ discreteSimplex α) : ∑ x : α, |p x - q x| ≤ 2 := by
  have hp' := mem_discreteSimplex_iff.mp hp; have hq' := mem_discreteSimplex_iff.mp hq
  calc ∑ x : α, |p x - q x| ≤ ∑ x : α, (|p x| + |q x|) := Finset.sum_le_sum fun _ _ ↦ abs_sub _ _
    _ = (∑ x : α, p x) + ∑ x : α, q x := by
        rw [Finset.sum_add_distrib]
        exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ ↦ abs_of_nonneg (hp'.1 x))
          (Finset.sum_congr rfl fun x _ ↦ abs_of_nonneg (hq'.1 x))
    _ = 2 := by rw [hp'.2, hq'.2]; norm_num

/-- Per-time-slice $L^1$ incremental bound `∑ x, |M̄ⁿ⁺¹ t x - M̄ⁿ t x| ≤ 2 / (n + 2)`. -/
theorem sum_abs_fictitiousPlayAvg_succ_sub_le {br : DiscreteFlow S → DiscreteFlow S}
    (hbr : ∀ M, IsDiscreteFlow M → IsDiscreteFlow (br M))
    {M₀bar : DiscreteFlow S} (hM₀ : IsDiscreteFlow M₀bar) (n : ℕ) (t : Fin (N + 1)) :
    ∑ x : S t, |fictitiousPlayAvg br M₀bar (n + 1) t x - fictitiousPlayAvg br M₀bar n t x| ≤
      2 / (n + 2 : ℝ) := by
  have hcur := isDiscreteFlow_fictitiousPlayAvg hbr hM₀ n
  have hpos : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
  simp_rw [fictitiousPlayAvg_succ_sub_eq, abs_mul, abs_of_pos hpos, ← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left
    (sum_abs_sub_le_two_of_mem_discreteSimplex
      (isDiscreteFlow_iff.mp (hbr _ hcur) t) (isDiscreteFlow_iff.mp hcur t)) hpos.le).trans_eq
    (by ring)

/-- Successive Cesàro increments vanish: `M̄ⁿ⁺¹ - M̄ⁿ → 0` as `n → ∞`. -/
theorem tendsto_fictitiousPlayAvg_succ_sub {br : DiscreteFlow S → DiscreteFlow S}
    (hbr : ∀ M, IsDiscreteFlow M → IsDiscreteFlow (br M))
    {M₀bar : DiscreteFlow S} (hM₀ : IsDiscreteFlow M₀bar) :
    Tendsto (fun n : ℕ ↦ fictitiousPlayAvg br M₀bar (n + 1) - fictitiousPlayAvg br M₀bar n)
      atTop (𝓝 0) := by
  rw [tendsto_pi_nhds]; intro t; rw [tendsto_pi_nhds]; intro x
  exact squeeze_zero_norm (fun n ↦ by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      abs_fictitiousPlayAvg_succ_sub_le hbr hM₀ n t x)
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

end Flows

end CesaroIterates

/-! ### Normalized $L^1$ Residual -/

section L1Residual

variable {N : ℕ} {S : Fin (N + 1) → Type*} [∀ t, Fintype (S t)]

/-- Normalized discrete $L^1$ residual between a flow `M` and its best response `br M`:
`flowL1Residual br M = (1 / (N + 1)) * ∑ t, ∑ x, |br M t x - M t x|`. -/
noncomputable def flowL1Residual (br : DiscreteFlow S → DiscreteFlow S) (M : DiscreteFlow S) : ℝ :=
  (1 / (N + 1 : ℝ)) * ∑ t : Fin (N + 1), ∑ x : S t, |br M t x - M t x|

lemma flowL1Residual_def (br : DiscreteFlow S → DiscreteFlow S) (M : DiscreteFlow S) :
    flowL1Residual br M =
      (1 / (N + 1 : ℝ)) * ∑ t : Fin (N + 1), ∑ x : S t, |br M t x - M t x| := by rfl

/-- `flowL1Residual` is always nonnegative. -/
theorem flowL1Residual_nonneg (br : DiscreteFlow S → DiscreteFlow S) (M : DiscreteFlow S) :
    0 ≤ flowL1Residual br M :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- `flowL1Residual br M = 0` if and only if `br M = M`. -/
@[simp, grind =]
theorem flowL1Residual_eq_zero_iff (br : DiscreteFlow S → DiscreteFlow S) (M : DiscreteFlow S) :
    flowL1Residual br M = 0 ↔ br M = M := by
  have hpos : (0 : ℝ) < 1 / (N + 1 : ℝ) := by positivity
  rw [flowL1Residual_def, mul_eq_zero, or_iff_right hpos.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  refine ⟨fun h ↦ funext fun t ↦ funext fun x ↦ ?_, fun heq t _ ↦
    Finset.sum_eq_zero fun x _ ↦ by rw [heq, sub_self, abs_zero]⟩
  have ht := h t (Finset.mem_univ t)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)] at ht
  exact sub_eq_zero.mp (abs_eq_zero.mp (ht x (Finset.mem_univ x)))

/-- On admissible flows with `IsDiscreteFlow (br M)`, `flowL1Residual br M ≤ 2`. -/
theorem flowL1Residual_le_two {br : DiscreteFlow S → DiscreteFlow S} {M : DiscreteFlow S}
    (hM : IsDiscreteFlow M) (hbr : IsDiscreteFlow (br M)) : flowL1Residual br M ≤ 2 := by
  rw [flowL1Residual_def]
  calc (1 / (N + 1 : ℝ)) * ∑ t : Fin (N + 1), ∑ x : S t, |br M t x - M t x|
      ≤ (1 / (N + 1 : ℝ)) * ∑ _t : Fin (N + 1), (2 : ℝ) := by
        gcongr with t _
        exact sum_abs_sub_le_two_of_mem_discreteSimplex
          (isDiscreteFlow_iff.mp hbr t) (isDiscreteFlow_iff.mp hM t)
    _ = 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp [(by positivity : (N : ℝ) + 1 ≠ 0)]

/-- Continuity of `flowL1Residual br` on `{M | IsDiscreteFlow M}` when `br` is continuous
there. -/
theorem continuousOn_flowL1Residual {br : DiscreteFlow S → DiscreteFlow S}
    (hbr : ContinuousOn br {M : DiscreteFlow S | IsDiscreteFlow M}) :
    ContinuousOn (flowL1Residual br) {M : DiscreteFlow S | IsDiscreteFlow M} := by
  rw [show flowL1Residual br =
    fun M ↦ (1 / (N + 1 : ℝ)) * ∑ t : Fin (N + 1), ∑ x : S t, |br M t x - M t x| from rfl]
  exact continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun t _ ↦
    continuousOn_finsetSum Finset.univ fun x _ ↦ continuous_abs.comp_continuousOn <|
      ((continuous_apply x).comp_continuousOn ((continuous_apply t).comp_continuousOn hbr)).sub
        ((continuous_apply x).comp (continuous_apply t)).continuousOn)

/-- If `u n → M*` and `br (u n) → M*`, then `flowL1Residual br (u n) → 0`. -/
theorem tendsto_flowL1Residual_zero_of_tendsto {br : DiscreteFlow S → DiscreteFlow S}
    {u : ℕ → DiscreteFlow S} {Mstar : DiscreteFlow S}
    (hu : Tendsto u atTop (𝓝 Mstar)) (hbr : Tendsto (fun n ↦ br (u n)) atTop (𝓝 Mstar)) :
    Tendsto (fun n ↦ flowL1Residual br (u n)) atTop (𝓝 0) := by
  let g : DiscreteFlow S × DiscreteFlow S → ℝ :=
    fun p ↦ (1 / (N + 1 : ℝ)) * ∑ t : Fin (N + 1), ∑ x : S t, |p.1 t x - p.2 t x|
  have hg : Continuous g := continuous_const.mul (continuous_finsetSum Finset.univ fun t _ ↦
    continuous_finsetSum Finset.univ fun x _ ↦ continuous_abs.comp <| by
      have hev : Continuous (fun M : DiscreteFlow S ↦ M t x) :=
        (continuous_apply x).comp (continuous_apply t)
      exact (hev.comp continuous_fst).sub (hev.comp continuous_snd))
  have h0 : g (Mstar, Mstar) = 0 := by simp [g]
  simpa only [Function.comp_def, g, h0, flowL1Residual_def] using
    (hg.continuousAt.tendsto.comp (hbr.prodMk_nhds hu))

end L1Residual

/-! ### Hellinger–Pinsker Inequality, Entropy Convexity, and Forward-Flow Stability -/

section HellingerPinsker

variable {α : Type*} [Fintype α]

/-- Elementary Hellinger–KL inequality `(√x - 1)^2 ≤ InformationTheory.klFun x` for all `0 ≤ x`,
proved via the exact identity `klFun (t^2) - (t - 1)^2 = 2 * t * klFun t`. -/
theorem sq_sqrt_sub_one_le_klFun {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x - 1) ^ 2 ≤ InformationTheory.klFun x := by
  set t := Real.sqrt x
  have hsq : t ^ 2 = x := Real.sq_sqrt hx
  have hid : InformationTheory.klFun x - (t - 1) ^ 2 = 2 * t * InformationTheory.klFun t := by
    rw [← hsq, InformationTheory.klFun_apply, InformationTheory.klFun_apply]
    by_cases h0 : t = 0
    · simp [h0]
    · rw [Real.log_pow]; push_cast; ring
  have hnn : 0 ≤ 2 * t * InformationTheory.klFun t :=
    mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg x))
      (InformationTheory.klFun_nonneg (Real.sqrt_nonneg x))
  linarith

/-- Finite-simplex Hellinger–Pinsker inequality: for `p, q ∈ discreteSimplex α` with
`∀ a, 0 < q a`, `(∑ a, |p a - q a|)^2 ≤ 4 * discreteKLDivergence p q`. -/
theorem sq_sum_abs_sub_le_four_mul_discreteKLDivergence {p q : α → ℝ}
    (hp : p ∈ discreteSimplex α) (hq : q ∈ discreteSimplex α) (hq_pos : ∀ a : α, 0 < q a) :
    (∑ a : α, |p a - q a|) ^ 2 ≤ 4 * discreteKLDivergence p q := by
  have hp' := mem_discreteSimplex_iff.mp hp
  have hq' := mem_discreteSimplex_iff.mp hq
  have hfact (a : α) :
      |p a - q a| = |Real.sqrt (p a) - Real.sqrt (q a)| * (Real.sqrt (p a) + Real.sqrt (q a)) := by
    have hdiff : p a - q a =
        (Real.sqrt (p a) - Real.sqrt (q a)) * (Real.sqrt (p a) + Real.sqrt (q a)) := by
      nlinarith [Real.sq_sqrt (hp'.1 a), Real.sq_sqrt (hq'.1 a)]
    rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun a : α ↦ |Real.sqrt (p a) - Real.sqrt (q a)|)
    (fun a : α ↦ Real.sqrt (p a) + Real.sqrt (q a))
  simp_rw [← hfact, sq_abs] at hcs
  have h1 : ∑ a : α, (Real.sqrt (p a) - Real.sqrt (q a)) ^ 2 ≤ discreteKLDivergence p q := by
    rw [discreteKLDivergence_eq_sum_klFun (hp'.2.trans hq'.2.symm) (fun a ↦ (hq_pos a).ne')]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hterm : (Real.sqrt (p a) - Real.sqrt (q a)) ^ 2 =
        q a * (Real.sqrt (p a / q a) - 1) ^ 2 := by
      rw [Real.sqrt_div (hp'.1 a)]
      have hsq : Real.sqrt (q a) ≠ 0 := (Real.sqrt_pos.mpr (hq_pos a)).ne'
      field_simp [hsq]; nlinarith [Real.sq_sqrt (hq_pos a).le]
    rw [hterm]
    exact mul_le_mul_of_nonneg_left
      (sq_sqrt_sub_one_le_klFun (div_nonneg (hp'.1 a) (hq_pos a).le)) (hq_pos a).le
  have h2 : ∑ a : α, (Real.sqrt (p a) + Real.sqrt (q a)) ^ 2 ≤ 4 := by
    calc ∑ a : α, (Real.sqrt (p a) + Real.sqrt (q a)) ^ 2
        ≤ ∑ a : α, (2 * p a + 2 * q a) := Finset.sum_le_sum fun a _ ↦ by
          nlinarith [sq_nonneg (Real.sqrt (p a) - Real.sqrt (q a)),
            Real.sq_sqrt (hp'.1 a), Real.sq_sqrt (hq'.1 a)]
      _ = 2 * (∑ a : α, p a) + 2 * (∑ a : α, q a) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 4 := by rw [hp'.2, hq'.2]; norm_num
  have h1nn : 0 ≤ ∑ a : α, (Real.sqrt (p a) - Real.sqrt (q a)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith [discreteKLDivergence_nonneg hp hq hq_pos]

/-- Perspective convexity of `discreteNegEntropy`: for nonnegative weights `s₁, s₂` and vectors
`p₁, p₂` with nonnegative coordinates, if `p` satisfies `(s₁ + s₂) * p a = s₁ * p₁ a + s₂ * p₂ a`
for all `a`, then
`(s₁ + s₂) * discreteNegEntropy p ≤ s₁ * discreteNegEntropy p₁ + s₂ * discreteNegEntropy p₂`. -/
theorem weighted_discreteNegEntropy_le {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    {p₁ p₂ p : α → ℝ} (hp₁ : ∀ a, 0 ≤ p₁ a) (hp₂ : ∀ a, 0 ≤ p₂ a)
    (hmix : ∀ a, (s₁ + s₂) * p a = s₁ * p₁ a + s₂ * p₂ a) :
    (s₁ + s₂) * discreteNegEntropy p ≤
      s₁ * discreteNegEntropy p₁ + s₂ * discreteNegEntropy p₂ := by
  by_cases hsum : s₁ + s₂ = 0
  · simp [show s₁ = 0 by linarith, show s₂ = 0 by linarith]
  · have hpos : 0 < s₁ + s₂ := lt_of_le_of_ne (add_nonneg hs₁ hs₂) (Ne.symm hsum)
    have hθsum : s₁ / (s₁ + s₂) + s₂ / (s₁ + s₂) = 1 := by field_simp [hpos.ne']
    rw [discreteNegEntropy_def, discreteNegEntropy_def, discreteNegEntropy_def,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hpa : p a = (s₁ / (s₁ + s₂)) * p₁ a + (s₂ / (s₁ + s₂)) * p₂ a := by
      have := hmix a; field_simp [hpos.ne'] at this ⊢; linarith
    have hconv := Real.convexOn_mul_log.2 (hp₁ a) (hp₂ a)
      (div_nonneg hs₁ hpos.le) (div_nonneg hs₂ hpos.le) hθsum
    simp only [smul_eq_mul] at hconv
    rw [hpa]
    have hmul := mul_le_mul_of_nonneg_left hconv hpos.le
    have hlhs : (s₁ + s₂) * ((s₁ / (s₁ + s₂)) * (p₁ a * Real.log (p₁ a)) +
        (s₂ / (s₁ + s₂)) * (p₂ a * Real.log (p₂ a))) =
        s₁ * (p₁ a * Real.log (p₁ a)) + s₂ * (p₂ a * Real.log (p₂ a)) := by
      field_simp [hpos.ne']
    linarith

end HellingerPinsker

section ForwardFlowStability

variable {N : ℕ} {S : Fin (N + 1) → Type*} {A : (t : Fin N) → S t.castSucc → Type*}
  [∀ t, Fintype (S t)] [∀ t x, Fintype (A t x)]

/-- Telescoping $L^1$ forward-flow stability from path-weighted KL divergence: for any Markov kernel
`P`, initial distribution `M₀ ∈ discreteSimplex (S 0)`, admissible policies `π₁, π₂` with
`∀ t x a, 0 < π₂ t x a`, and every time index `t : Fin (N + 1)`,
`∑ y, |M₁ t y - M₂ t y| ≤ 2 * t.val * √(∑ s, ∑ x, M₁ s x * KL(π₁ s x ‖ π₂ s x))`. -/
theorem sum_abs_markovForwardFlow_sub_le_sqrt_kl
    {P : (t : Fin N) → (x : S t.castSucc) → A t x → S t.succ → ℝ}
    (hP : IsMarkovTransitionKernel P) {M₀ : S 0 → ℝ} (hM₀ : M₀ ∈ discreteSimplex (S 0))
    {π₁ π₂ : DiscretePolicy A} (hπ₁ : IsDiscretePolicy π₁) (hπ₂ : IsDiscretePolicy π₂)
    (hπ₂_pos : ∀ t x a, 0 < π₂ t x a) (t : Fin (N + 1)) :
    ∑ y : S t, |markovForwardFlow P M₀ π₁ t y - markovForwardFlow P M₀ π₂ t y| ≤
      2 * (t.val : ℝ) * Real.sqrt
        (∑ s : Fin N, ∑ x : S s.castSucc,
          markovForwardFlow P M₀ π₁ s.castSucc x *
            discreteKLDivergence (π₁ s x) (π₂ s x)) := by
  let M₁ := markovForwardFlow P M₀ π₁; let M₂ := markovForwardFlow P M₀ π₂
  have hM₁ : IsDiscreteFlow M₁ := isDiscreteFlow_markovForwardFlow hP hM₀ hπ₁
  let KL : ℝ := ∑ s : Fin N, ∑ x : S s.castSucc,
    M₁ s.castSucc x * discreteKLDivergence (π₁ s x) (π₂ s x)
  have hP' := isMarkovTransitionKernel_iff.mp hP
  have hπ₁' := isDiscretePolicy_iff.mp hπ₁
  have hπ₂' := isDiscretePolicy_iff.mp hπ₂
  have hkl_nn (s : Fin N) :
      0 ≤ ∑ x : S s.castSucc, M₁ s.castSucc x * discreteKLDivergence (π₁ s x) (π₂ s x) :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (hM₁.nonneg s.castSucc x)
      (discreteKLDivergence_nonneg (hπ₁' s x) (hπ₂' s x) (hπ₂_pos s x))
  have hstep (s : Fin N) :
      ∑ y : S s.succ, |M₁ s.succ y - M₂ s.succ y| ≤
        (∑ x : S s.castSucc, |M₁ s.castSucc x - M₂ s.castSucc x|) + 2 * Real.sqrt KL := by
    have htri : ∑ y : S s.succ, |M₁ s.succ y - M₂ s.succ y| ≤
        (∑ y : S s.succ, ∑ x : S s.castSucc,
          |M₁ s.castSucc x - M₂ s.castSucc x| * markovPolicyTransition P π₂ s x y) +
        (∑ y : S s.succ, ∑ x : S s.castSucc, M₁ s.castSucc x *
          |markovPolicyTransition P π₁ s x y - markovPolicyTransition P π₂ s x y|) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      rw [← Finset.sum_add_distrib, show M₁ s.succ y - M₂ s.succ y =
          ∑ x : S s.castSucc,
            ((M₁ s.castSucc x - M₂ s.castSucc x) * markovPolicyTransition P π₂ s x y +
              M₁ s.castSucc x *
                (markovPolicyTransition P π₁ s x y - markovPolicyTransition P π₂ s x y)) from by
        simp only [M₁, M₂, markovForwardFlow_succ, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦
        (abs_add_le _ _).trans ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg
        ((mem_discreteSimplex_iff.mp (markovPolicyTransition_mem_discreteSimplex hP hπ₂ s x)).1 y),
        abs_of_nonneg (hM₁.nonneg s.castSucc x)]
    have hpart1 : ∑ y : S s.succ, ∑ x : S s.castSucc,
        |M₁ s.castSucc x - M₂ s.castSucc x| * markovPolicyTransition P π₂ s x y =
        ∑ x : S s.castSucc, |M₁ s.castSucc x - M₂ s.castSucc x| := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ ↦ by
        rw [← Finset.mul_sum, (mem_discreteSimplex_iff.mp
          (markovPolicyTransition_mem_discreteSimplex hP hπ₂ s x)).2, mul_one]
    have hpart2 : ∑ y : S s.succ, ∑ x : S s.castSucc, M₁ s.castSucc x *
        |markovPolicyTransition P π₁ s x y - markovPolicyTransition P π₂ s x y| ≤
        ∑ x : S s.castSucc, M₁ s.castSucc x * ∑ a : A s x, |π₁ s x a - π₂ s x a| := by
      rw [Finset.sum_comm]; refine Finset.sum_le_sum fun x _ ↦ by
        rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (hM₁.nonneg s.castSucc x)
        calc ∑ y : S s.succ, |markovPolicyTransition P π₁ s x y - markovPolicyTransition P π₂ s x y|
            ≤ ∑ y : S s.succ, ∑ a : A s x, |π₁ s x a - π₂ s x a| * P s x a y :=
              Finset.sum_le_sum fun y _ ↦ by
                simp only [markovPolicyTransition_def, ← Finset.sum_sub_distrib, ← sub_mul]
                exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ by
                  rw [abs_mul, abs_of_nonneg (hP'.1 s x a y)])
          _ = ∑ a : A s x, |π₁ s x a - π₂ s x a| := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.mul_sum, hP'.2 s x a, mul_one]
    have hcs_kl : (∑ x : S s.castSucc,
        M₁ s.castSucc x * ∑ a : A s x, |π₁ s x a - π₂ s x a|) ^ 2 ≤ 4 * KL := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun x : S s.castSucc ↦ Real.sqrt (M₁ s.castSucc x))
        (fun x : S s.castSucc ↦ Real.sqrt (M₁ s.castSucc x) * ∑ a : A s x, |π₁ s x a - π₂ s x a|)
      have hl : (∑ x : S s.castSucc, Real.sqrt (M₁ s.castSucc x) *
          (Real.sqrt (M₁ s.castSucc x) * ∑ a : A s x, |π₁ s x a - π₂ s x a|)) =
          ∑ x : S s.castSucc, M₁ s.castSucc x * ∑ a : A s x, |π₁ s x a - π₂ s x a| :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [← mul_assoc, Real.mul_self_sqrt (hM₁.nonneg s.castSucc x)]
      have hr1 : ∑ x : S s.castSucc, Real.sqrt (M₁ s.castSucc x) ^ 2 = 1 := by
        simp_rw [Real.sq_sqrt (hM₁.nonneg s.castSucc _)]; exact hM₁.sum_eq_one s.castSucc
      have hr2 : ∑ x : S s.castSucc,
          (Real.sqrt (M₁ s.castSucc x) * ∑ a : A s x, |π₁ s x a - π₂ s x a|) ^ 2 ≤
          4 * ∑ x : S s.castSucc, M₁ s.castSucc x * discreteKLDivergence (π₁ s x) (π₂ s x) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [mul_pow, Real.sq_sqrt (hM₁.nonneg s.castSucc x)]
        exact (mul_le_mul_of_nonneg_left (sq_sum_abs_sub_le_four_mul_discreteKLDivergence
          (hπ₁' s x) (hπ₂' s x) (hπ₂_pos s x)) (hM₁.nonneg s.castSucc x)).trans_eq (by ring)
      rw [hl, hr1, one_mul] at hcs
      linarith [Finset.single_le_sum (fun r _ ↦ hkl_nn r) (Finset.mem_univ s)]
    have hnn : 0 ≤ ∑ x : S s.castSucc, M₁ s.castSucc x * ∑ a : A s x, |π₁ s x a - π₂ s x a| :=
      Finset.sum_nonneg fun x _ ↦ mul_nonneg (hM₁.nonneg s.castSucc x)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    nlinarith [Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ) fun r _ ↦ hkl_nn r),
      Real.sqrt_nonneg KL]
  induction t using Fin.induction with
  | zero => simp [markovForwardFlow_zero]
  | succ s ih =>
    rw [show ((s.succ : Fin (N + 1)).val : ℝ) = (s.castSucc.val : ℝ) + 1 by simp [Fin.val_castSucc]]
    linarith [hstep s]

end ForwardFlowStability

/-! ### Hadikhanloo–Silva Convergence for Entropy-Regularized Markov MFGs -/

section HadikhanlooSilva

variable {N : ℕ} {S : Fin (N + 1) → Type*} {A : (t : Fin N) → S t.castSucc → Type*}
  [∀ t, Fintype (S t)] [∀ t x, Fintype (A t x)]

private def costPairing (W : DiscreteFlow S) (dC : (t : Fin N) → S t.castSucc → ℝ)
    (dG : S (Fin.last N) → ℝ) : ℝ :=
  (∑ t : Fin N, ∑ x : S t.castSucc, W t.castSucc x * dC t x) +
    ∑ x : S (Fin.last N), W (Fin.last N) x * dG x

private lemma costPairing_sub (W₁ W₂ : DiscreteFlow S) (dC : (t : Fin N) → S t.castSucc → ℝ)
    (dG : S (Fin.last N) → ℝ) :
    costPairing (W₁ - W₂) dC dG = costPairing W₁ dC dG - costPairing W₂ dC dG := by
  simp only [costPairing, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]; ring

private lemma sum_mul_le_mul_bound {α : Type*} [Fintype α] {w f : α → ℝ} {R Δ : ℝ}
    (hΔ : 0 ≤ Δ) (hw : ∑ x : α, |w x| ≤ R) (hf : ∀ x, |f x| ≤ Δ) :
    ∑ x : α, w x * f x ≤ R * Δ :=
  calc ∑ x : α, w x * f x ≤ (∑ x : α, |w x|) * Δ := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun x _ ↦ (le_abs_self _).trans
          ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)))
    _ ≤ R * Δ := mul_le_mul_of_nonneg_right hw hΔ

private lemma costPairing_le_of_bound {W : DiscreteFlow S}
    {dC : (t : Fin N) → S t.castSucc → ℝ} {dG : S (Fin.last N) → ℝ} {R Δ : ℝ}
    (hΔ : 0 ≤ Δ) (hW : ∀ t : Fin (N + 1), ∑ x : S t, |W t x| ≤ R)
    (hc : ∀ t x, |dC t x| ≤ Δ) (hg : ∀ x, |dG x| ≤ Δ) :
    costPairing W dC dG ≤ ((N : ℝ) + 1) * (R * Δ) := by
  have h1 : ∑ t : Fin N, ∑ x : S t.castSucc, W t.castSucc x * dC t x ≤ (N : ℝ) * (R * Δ) :=
    (Finset.sum_le_sum fun t _ ↦ sum_mul_le_mul_bound hΔ (hW t.castSucc) (hc t)).trans <| by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 := sum_mul_le_mul_bound hΔ (hW (Fin.last N)) hg
  dsimp only [costPairing]; linarith

private lemma continuousOn_of_l1_lipschitz {α : Type*} [Fintype α] {f : (α → ℝ) → ℝ}
    {s : Set (α → ℝ)} (hlip : ∃ K : ℝ, 0 ≤ K ∧ ∀ μ ∈ s, ∀ ν ∈ s,
      |f μ - f ν| ≤ K * ∑ y : α, |μ y - ν y|) : ContinuousOn f s := by
  obtain ⟨K, hK, hbd⟩ := hlip
  rw [Metric.continuousOn_iff]; intro μ hμ ε hε
  let M : ℝ := K * (Fintype.card α : ℝ) + 1
  have hM : 0 < M := by positivity
  refine ⟨ε / M, div_pos hε hM, fun ν hν hdist ↦ ?_⟩
  rw [Real.dist_eq]
  have hsum : ∑ y : α, |ν y - μ y| ≤ (Fintype.card α : ℝ) * (ε / M) :=
    calc ∑ y : α, |ν y - μ y| ≤ ∑ _y : α, (ε / M) := Finset.sum_le_sum fun y _ ↦ by
            have hy := dist_le_pi_dist ν μ y; rw [Real.dist_eq] at hy; exact hy.trans hdist.le
      _ = (Fintype.card α : ℝ) * (ε / M) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc |f ν - f μ| ≤ (K * (Fintype.card α : ℝ)) * (ε / M) := by
        simpa only [mul_assoc] using (hbd ν hν μ hμ).trans (mul_le_mul_of_nonneg_left hsum hK)
    _ < M * (ε / M) := mul_lt_mul_of_pos_right (by dsimp [M]; linarith) (div_pos hε hM)
    _ = ε := mul_div_cancel₀ ε hM.ne'

private lemma tendsto_harmonic_cesaro :
    Tendsto (fun m : ℕ ↦ (1 / ((m : ℝ) + 1)) * ∑ k ∈ Finset.range m, (1 / ((k : ℝ) + 3)))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / δ)
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * (K : ℝ) / δ)
  refine ⟨max K M, fun m hm ↦ ?_⟩
  have hKm : K ≤ m := (le_max_left K M).trans hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ by positivity))]
  have hhead : ∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 3) ≤ (K : ℝ) :=
    (Finset.sum_le_sum fun k _ ↦ by rw [div_le_one (by positivity)]; linarith).trans (by simp)
  have htail : ∑ k ∈ Finset.Ico K m, (1 : ℝ) / ((k : ℝ) + 3) ≤ (m : ℝ) * (δ / 2) :=
    calc ∑ k ∈ Finset.Ico K m, (1 : ℝ) / ((k : ℝ) + 3)
        ≤ ∑ _k ∈ Finset.Ico K m, (δ / 2) := Finset.sum_le_sum fun k hk ↦ by
          have hKk : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Finset.mem_Ico.mp hk).1
          rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 3) (by positivity)]
          nlinarith [(div_lt_iff₀ hδ).mp hK]
      _ = ((m - K : ℕ) : ℝ) * (δ / 2) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (m : ℝ) * (δ / 2) := by gcongr; exact Nat.cast_le.mpr (Nat.sub_le m K)
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hMlt : (K : ℝ) < ((m : ℝ) + 1) * (δ / 2) := by
    have : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr ((le_max_right K M).trans hm)
    nlinarith [(div_lt_iff₀ hδ).mp hM]
  calc (1 / ((m : ℝ) + 1)) * ∑ k ∈ Finset.range m, (1 / ((k : ℝ) + 3))
      = (1 / ((m : ℝ) + 1)) * ((∑ k ∈ Finset.range K, 1 / ((k : ℝ) + 3)) +
          ∑ k ∈ Finset.Ico K m, 1 / ((k : ℝ) + 3)) := by rw [Finset.sum_range_add_sum_Ico _ hKm]
    _ ≤ (1 / ((m : ℝ) + 1)) * ((K : ℝ) + (m : ℝ) * (δ / 2)) := by gcongr
    _ < (1 / ((m : ℝ) + 1)) * (((m : ℝ) + 1) * (δ / 2) + ((m : ℝ) + 1) * (δ / 2)) := by
        gcongr; nlinarith
    _ = δ := by field_simp [hm1.ne']; ring

variable [∀ t x, Nonempty (A t x)]

private lemma symmetrized_kl_pairing_le_sq
    {P : (t : Fin N) → (x : S t.castSucc) → A t x → S t.succ → ℝ}
    (hP : IsMarkovTransitionKernel P)
    (actionCost : (t : Fin N) → (x : S t.castSucc) → A t x → ℝ)
    (couplingCost : (t : Fin N) → (S t.castSucc → ℝ) → S t.castSucc → ℝ)
    (termCost : (S (Fin.last N) → ℝ) → S (Fin.last N) → ℝ)
    {ε : ℝ} (hε : 0 < ε) {M₀ : S 0 → ℝ} (hM₀ : M₀ ∈ discreteSimplex (S 0))
    (M₁ M₂ : DiscreteFlow S) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hc : ∀ (t : Fin N) (x : S t.castSucc),
      |couplingCost t (M₂ t.castSucc) x - couplingCost t (M₁ t.castSucc) x| ≤ Δ)
    (hg : ∀ x : S (Fin.last N),
      |termCost (M₂ (Fin.last N)) x - termCost (M₁ (Fin.last N)) x| ≤ Δ) :
    let run := fun t μ x a ↦ actionCost t x a + couplingCost t μ x
    let BR₁ := markovEntropicBestResponse P run termCost ε M₀ M₁
    let BR₂ := markovEntropicBestResponse P run termCost ε M₀ M₂
    costPairing (BR₁ - BR₂)
      (fun t x ↦ couplingCost t (M₂ t.castSucc) x - couplingCost t (M₁ t.castSucc) x)
      (fun x ↦ termCost (M₂ (Fin.last N)) x - termCost (M₁ (Fin.last N)) x) ≤
      (4 * (N : ℝ) ^ 2 * ((N : ℝ) + 1) ^ 2 / ε) * Δ ^ 2 := by
  dsimp only
  let run t μ x a := actionCost t x a + couplingCost t μ x
  let π₁ := markovEntropicPolicy P run termCost ε M₁
  let π₂ := markovEntropicPolicy P run termCost ε M₂
  let BR₁ := markovEntropicBestResponse P run termCost ε M₀ M₁
  let BR₂ := markovEntropicBestResponse P run termCost ε M₀ M₂
  let KL₁ : ℝ := ∑ t : Fin N, ∑ x : S t.castSucc,
    BR₁ t.castSucc x * discreteKLDivergence (π₁ t x) (π₂ t x)
  let KL₂ : ℝ := ∑ t : Fin N, ∑ x : S t.castSucc,
    BR₂ t.castSucc x * discreteKLDivergence (π₂ t x) (π₁ t x)
  have hπ₁ := isDiscretePolicy_markovEntropicPolicy P run termCost ε M₁
  have hπ₂ := isDiscretePolicy_markovEntropicPolicy P run termCost ε M₂
  have hπ₁' := isDiscretePolicy_iff.mp hπ₁
  have hπ₂' := isDiscretePolicy_iff.mp hπ₂
  have hKL₁_nn : 0 ≤ KL₁ := Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun x _ ↦
    mul_nonneg ((isDiscreteFlow_markovEntropicBestResponse hP run termCost ε hM₀ M₁).nonneg _ x)
      (discreteKLDivergence_nonneg (hπ₁' t x) (hπ₂' t x)
        (markovEntropicPolicy_pos P run termCost ε M₂ t x))
  have hKL₂_nn : 0 ≤ KL₂ := Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun x _ ↦
    mul_nonneg ((isDiscreteFlow_markovEntropicBestResponse hP run termCost ε hM₀ M₂).nonneg _ x)
      (discreteKLDivergence_nonneg (hπ₂' t x) (hπ₁' t x)
        (markovEntropicPolicy_pos P run termCost ε M₁ t x))
  have hid := markovEntropic_symmetrized_kl_eq_zero actionCost couplingCost termCost P hε.ne'
    M₀ M₁ M₂
  dsimp only at hid
  have hpair_eq : costPairing (BR₁ - BR₂)
      (fun t x ↦ couplingCost t (M₂ t.castSucc) x - couplingCost t (M₁ t.castSucc) x)
      (fun x ↦ termCost (M₂ (Fin.last N)) x - termCost (M₁ (Fin.last N)) x) =
      ε * (KL₁ + KL₂) := by
    simp only [costPairing, Pi.sub_apply]
    simp_rw [← neg_sub (couplingCost _ (M₁ _) _), ← neg_sub (termCost (M₁ _) _),
      mul_neg, Finset.sum_neg_distrib]
    linarith [hid]
  have hslice_le (t : Fin (N + 1)) :
      ∑ x : S t, |(BR₁ - BR₂) t x| ≤ 2 * (N : ℝ) * Real.sqrt (KL₁ + KL₂) := by
    have hst := sum_abs_markovForwardFlow_sub_le_sqrt_kl hP hM₀ hπ₁ hπ₂
      (markovEntropicPolicy_pos P run termCost ε M₂) t
    have htN : (t.val : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ t.isLt)
    calc ∑ x : S t, |(BR₁ - BR₂) t x| ≤ 2 * (t.val : ℝ) * Real.sqrt KL₁ := by
            simpa only [Pi.sub_apply, BR₁, BR₂, markovEntropicBestResponse_def, KL₁] using hst
      _ ≤ 2 * (N : ℝ) * Real.sqrt (KL₁ + KL₂) := by gcongr; exact le_add_of_nonneg_right hKL₂_nn
  have hbound : ε * (KL₁ + KL₂) ≤
      ((N : ℝ) + 1) * (2 * (N : ℝ) * Real.sqrt (KL₁ + KL₂) * Δ) :=
    hpair_eq ▸ costPairing_le_of_bound hΔ hslice_le hc hg
  rw [hpair_eq]; set K := KL₁ + KL₂; set B := 2 * (N : ℝ) * ((N : ℝ) + 1) * Δ
  have hsq : Real.sqrt K ^ 2 = K := Real.sq_sqrt (add_nonneg hKL₁_nn hKL₂_nn)
  have hlin : ε * Real.sqrt K ≤ B := by
    by_cases hK0 : Real.sqrt K = 0
    · rw [hK0, mul_zero]; positivity
    · have : 0 < Real.sqrt K := lt_of_le_of_ne (Real.sqrt_nonneg K) (Ne.symm hK0); nlinarith
  rw [show (4 * (N : ℝ) ^ 2 * ((N : ℝ) + 1) ^ 2 / ε) * Δ ^ 2 = B ^ 2 / ε by dsimp [B]; ring,
    le_div_iff₀ hε]
  calc ε * K * ε = (ε * Real.sqrt K) ^ 2 := by rw [mul_pow, hsq]; ring
    _ ≤ B ^ 2 := by nlinarith [mul_nonneg hε.le (Real.sqrt_nonneg K)]

private noncomputable def avgSeqFlow (B : ℕ → DiscreteFlow S) (m : ℕ) : DiscreteFlow S :=
  fun t x ↦ (1 / ((m : ℝ) + 1)) * ∑ k ∈ Finset.range (m + 1), B k t x

private noncomputable def avgSeqQ (B : ℕ → DiscreteFlow S) (π : ℕ → DiscretePolicy A)
    (m : ℕ) (t : Fin N) (x : S t.castSucc) (a : A t x) : ℝ :=
  (1 / ((m : ℝ) + 1)) * ∑ k ∈ Finset.range (m + 1), B k t.castSucc x * π k t x a

private noncomputable def avgSeqPolicy (B : ℕ → DiscreteFlow S) (π : ℕ → DiscretePolicy A)
    (m : ℕ) : DiscretePolicy A := by
  classical
  exact fun t x a ↦
    if avgSeqFlow B m t.castSucc x = 0 then (Fintype.card (A t x) : ℝ)⁻¹
    else avgSeqQ B π m t x a / avgSeqFlow B m t.castSucc x

private lemma isDiscreteFlow_avgSeqFlow {B : ℕ → DiscreteFlow S} (hB : ∀ k, IsDiscreteFlow (B k))
    (m : ℕ) : IsDiscreteFlow (avgSeqFlow B m) := isDiscreteFlow_iff.mpr fun t ↦ by
  rw [mem_discreteSimplex_iff]
  refine ⟨fun x ↦ mul_nonneg (by positivity)
    (Finset.sum_nonneg fun k _ ↦ (hB k).nonneg t x), ?_⟩
  simp only [avgSeqFlow, ← Finset.mul_sum]; rw [Finset.sum_comm]
  have h1 : ∑ k ∈ Finset.range (m + 1), ∑ x : S t, B k t x = (m : ℝ) + 1 := by
    simp_rw [(hB _).sum_eq_one t, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast; ring
  rw [h1]; field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]

omit [∀ t, Fintype (S t)] [∀ t x, Nonempty (A t x)] in
private lemma avgSeqQ_sum {B : ℕ → DiscreteFlow S} {π : ℕ → DiscretePolicy A}
    (hπ : ∀ k, IsDiscretePolicy (π k)) (m : ℕ) (t : Fin N) (x : S t.castSucc) :
    ∑ a : A t x, avgSeqQ B π m t x a = avgSeqFlow B m t.castSucc x := by
  simp only [avgSeqQ, avgSeqFlow, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [← Finset.mul_sum, (mem_discreteSimplex_iff.mp (isDiscretePolicy_iff.mp (hπ k) t x)).2,
      mul_one]

omit [∀ t x, Nonempty (A t x)] in
private lemma avgSeqFlow_mul_policy {B : ℕ → DiscreteFlow S} (hB : ∀ k, IsDiscreteFlow (B k))
    {π : ℕ → DiscretePolicy A} (hπ : ∀ k, IsDiscretePolicy (π k))
    (m : ℕ) (t : Fin N) (x : S t.castSucc) (a : A t x) :
    avgSeqFlow B m t.castSucc x * avgSeqPolicy B π m t x a = avgSeqQ B π m t x a := by
  classical
  dsimp only [avgSeqPolicy]; split_ifs with h0
  · have hqnn (b : A t x) : 0 ≤ avgSeqQ B π m t x b :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦
        mul_nonneg ((hB k).nonneg t.castSucc x)
          ((mem_discreteSimplex_iff.mp (isDiscretePolicy_iff.mp (hπ k) t x)).1 b))
    have ha0 : avgSeqQ B π m t x a = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hqnn b).mp
        ((avgSeqQ_sum hπ m t x).trans h0) a (Finset.mem_univ a)
    rw [h0, zero_mul, ha0]
  · exact mul_div_cancel₀ _ h0

private lemma isDiscretePolicy_avgSeqPolicy {B : ℕ → DiscreteFlow S}
    (hB : ∀ k, IsDiscreteFlow (B k)) {π : ℕ → DiscretePolicy A}
    (hπ : ∀ k, IsDiscretePolicy (π k)) (m : ℕ) : IsDiscretePolicy (avgSeqPolicy B π m) := by
  classical
  rw [isDiscretePolicy_iff]
  intro t x; by_cases h0 : avgSeqFlow B m t.castSucc x = 0
  · rw [show avgSeqPolicy B π m t x = fun _ ↦ (Fintype.card (A t x) : ℝ)⁻¹ from
      funext fun a ↦ by simp only [avgSeqPolicy, h0, ↓reduceIte]]
    exact uniform_mem_discreteSimplex
  · rw [show avgSeqPolicy B π m t x = fun a ↦ avgSeqQ B π m t x a / avgSeqFlow B m t.castSucc x
      from funext fun a ↦ by simp only [avgSeqPolicy, h0, ↓reduceIte], mem_discreteSimplex_iff]
    have hpos : 0 < avgSeqFlow B m t.castSucc x :=
      lt_of_le_of_ne ((isDiscreteFlow_avgSeqFlow hB m).nonneg t.castSucc x) (Ne.symm h0)
    refine ⟨fun a ↦ div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦
      mul_nonneg ((hB k).nonneg t.castSucc x)
        ((mem_discreteSimplex_iff.mp (isDiscretePolicy_iff.mp (hπ k) t x)).1 a)))
      hpos.le, by rw [← Finset.sum_div, avgSeqQ_sum hπ m t x, div_self h0]⟩

omit [∀ t x, Nonempty (A t x)] in
private lemma markovForwardFlow_avgSeqPolicy
    {P : (t : Fin N) → (x : S t.castSucc) → A t x → S t.succ → ℝ} (M₀ : S 0 → ℝ)
    {B : ℕ → DiscreteFlow S} (hB : ∀ k, IsDiscreteFlow (B k))
    {π : ℕ → DiscretePolicy A} (hπ : ∀ k, IsDiscretePolicy (π k))
    (hfwd : ∀ k, B k = markovForwardFlow P M₀ (π k)) (m : ℕ) :
    markovForwardFlow P M₀ (avgSeqPolicy B π m) = avgSeqFlow B m := by
  funext t
  induction t using Fin.induction with
  | zero =>
    funext x; rw [markovForwardFlow_zero]
    have hb0 (k : ℕ) : B k 0 x = M₀ x := by rw [hfwd k, markovForwardFlow_zero]
    simp only [avgSeqFlow, hb0, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]
  | succ s ih =>
    funext y; rw [markovForwardFlow_succ, ih]
    simp_rw [markovPolicyTransition_def, Finset.mul_sum]
    have hrew : ∑ x : S s.castSucc, ∑ a : A s x,
        avgSeqFlow B m s.castSucc x * (avgSeqPolicy B π m s x a * P s x a y) =
        ∑ x : S s.castSucc, ∑ a : A s x, avgSeqQ B π m s x a * P s x a y :=
      Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun a _ ↦ by
        rw [← mul_assoc, avgSeqFlow_mul_policy hB hπ]
    rw [hrew]; simp only [avgSeqQ, avgSeqFlow]
    calc ∑ x : S s.castSucc, ∑ a : A s x,
            (1 / ((m : ℝ) + 1) * ∑ k ∈ Finset.range (m + 1),
              B k s.castSucc x * π k s x a) * P s x a y
        = ∑ k ∈ Finset.range (m + 1), 1 / ((m : ℝ) + 1) *
            ∑ x : S s.castSucc, ∑ a : A s x, B k s.castSucc x * (π k s x a * P s x a y) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun x _ ↦
            Finset.sum_congr rfl fun a _ ↦ by ring
      _ = 1 / ((m : ℝ) + 1) * ∑ k ∈ Finset.range (m + 1), B k s.succ y := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1; rw [hfwd k, markovForwardFlow_succ]
          exact Finset.sum_congr rfl fun x _ ↦ by
            rw [markovPolicyTransition_def, Finset.mul_sum, ← hfwd k]

omit [∀ t, Fintype (S t)] in
private lemma avgSeqFlow_succ (B : ℕ → DiscreteFlow S) (m : ℕ) (t : Fin (N + 1)) (x : S t) :
    avgSeqFlow B (m + 1) t x = (((m : ℝ) + 1) / ((m : ℝ) + 2)) * avgSeqFlow B m t x +
      (1 / ((m : ℝ) + 2)) * B (m + 1) t x := by
  simp only [avgSeqFlow, Finset.sum_range_succ]
  rw [show ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 by push_cast; ring]
  field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]

omit [∀ t, Fintype (S t)] [∀ t x, Fintype (A t x)] [∀ t x, Nonempty (A t x)] in
private lemma avgSeqQ_succ (B : ℕ → DiscreteFlow S) (π : ℕ → DiscretePolicy A) (m : ℕ)
    (t : Fin N) (x : S t.castSucc) (a : A t x) :
    avgSeqQ B π (m + 1) t x a = (((m : ℝ) + 1) / ((m : ℝ) + 2)) * avgSeqQ B π m t x a +
      (1 / ((m : ℝ) + 2)) * (B (m + 1) t.castSucc x * π (m + 1) t x a) := by
  simp only [avgSeqQ, Finset.sum_range_succ]
  rw [show ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 by push_cast; ring]
  field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]

private lemma totalEntropicCost_avgSeq_succ_le
    (run : (t : Fin N) → (S t.castSucc → ℝ) → (x : S t.castSucc) → A t x → ℝ)
    (termCost : (S (Fin.last N) → ℝ) → S (Fin.last N) → ℝ) {ε : ℝ} (hε : 0 < ε)
    {B : ℕ → DiscreteFlow S} (hB : ∀ k, IsDiscreteFlow (B k))
    {π : ℕ → DiscretePolicy A} (hπ : ∀ k, IsDiscretePolicy (π k))
    (m : ℕ) (M : DiscreteFlow S) :
    totalEntropicCost run termCost ε (avgSeqFlow B (m + 1)) (avgSeqPolicy B π (m + 1)) M ≤
      (((m : ℝ) + 1) / ((m : ℝ) + 2)) *
        totalEntropicCost run termCost ε (avgSeqFlow B m) (avgSeqPolicy B π m) M +
      (1 / ((m : ℝ) + 2)) * totalEntropicCost run termCost ε (B (m + 1)) (π (m + 1)) M := by
  rw [totalEntropicCost_def, totalEntropicCost_def, totalEntropicCost_def]
  set w₁ : ℝ := ((m : ℝ) + 1) / ((m : ℝ) + 2); set w₂ : ℝ := 1 / ((m : ℝ) + 2)
  have hterm : ∑ x : S (Fin.last N),
      avgSeqFlow B (m + 1) (Fin.last N) x * termCost (M (Fin.last N)) x =
      w₁ * (∑ x : S (Fin.last N), avgSeqFlow B m (Fin.last N) x * termCost (M (Fin.last N)) x) +
      w₂ * (∑ x : S (Fin.last N), B (m + 1) (Fin.last N) x * termCost (M (Fin.last N)) x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [avgSeqFlow_succ]; ring
  suffices hrun : ∑ t : Fin N, ∑ x : S t.castSucc, avgSeqFlow B (m + 1) t.castSucc x *
        ((∑ a : A t x, avgSeqPolicy B π (m + 1) t x a * run t (M t.castSucc) x a) +
          ε * discreteNegEntropy (avgSeqPolicy B π (m + 1) t x)) ≤
      w₁ * (∑ t : Fin N, ∑ x : S t.castSucc, avgSeqFlow B m t.castSucc x *
        ((∑ a : A t x, avgSeqPolicy B π m t x a * run t (M t.castSucc) x a) +
          ε * discreteNegEntropy (avgSeqPolicy B π m t x))) +
      w₂ * (∑ t : Fin N, ∑ x : S t.castSucc, B (m + 1) t.castSucc x *
        ((∑ a : A t x, π (m + 1) t x a * run t (M t.castSucc) x a) +
          ε * discreteNegEntropy (π (m + 1) t x))) by linarith
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hL (k : ℕ) : avgSeqFlow B k t.castSucc x *
      ∑ a : A t x, avgSeqPolicy B π k t x a * run t (M t.castSucc) x a =
      ∑ a : A t x, avgSeqQ B π k t x a * run t (M t.castSucc) x a := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [← mul_assoc, avgSeqFlow_mul_policy hB hπ]
  have hlin : avgSeqFlow B (m + 1) t.castSucc x *
      (∑ a : A t x, avgSeqPolicy B π (m + 1) t x a * run t (M t.castSucc) x a) =
      w₁ * (avgSeqFlow B m t.castSucc x *
        ∑ a : A t x, avgSeqPolicy B π m t x a * run t (M t.castSucc) x a) +
      w₂ * (B (m + 1) t.castSucc x *
        ∑ a : A t x, π (m + 1) t x a * run t (M t.castSucc) x a) := by
    rw [hL (m + 1), hL m, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [avgSeqQ_succ]; dsimp only [w₁, w₂]; ring
  have hm_eq := avgSeqFlow_succ B m t.castSucc x
  have hent := weighted_discreteNegEntropy_le
    (mul_nonneg (by positivity : 0 ≤ w₁) ((isDiscreteFlow_avgSeqFlow hB m).nonneg t.castSucc x))
    (mul_nonneg (by positivity : 0 ≤ w₂) ((hB (m + 1)).nonneg t.castSucc x))
    (fun a ↦
      (mem_discreteSimplex_iff.mp
        (isDiscretePolicy_iff.mp (isDiscretePolicy_avgSeqPolicy hB hπ m) t x)).1 a)
    (fun a ↦ (mem_discreteSimplex_iff.mp (isDiscretePolicy_iff.mp (hπ (m + 1)) t x)).1 a)
    (fun a ↦ by
      rw [← hm_eq, avgSeqFlow_mul_policy hB hπ, avgSeqQ_succ, ← avgSeqFlow_mul_policy hB hπ]; ring)
  rw [← hm_eq] at hent
  nlinarith [mul_le_mul_of_nonneg_left hent hε.le]

section Convergence

variable {P : (t : Fin N) → (x : S t.castSucc) → A t x → S t.succ → ℝ}
  (hP : IsMarkovTransitionKernel P)
  (actionCost : (t : Fin N) → (x : S t.castSucc) → A t x → ℝ)
  (couplingCost : (t : Fin N) → (S t.castSucc → ℝ) → S t.castSucc → ℝ)
  (termCost : (S (Fin.last N) → ℝ) → S (Fin.last N) → ℝ)
  (hmono_c : ∀ (t : Fin N) (μ ν : S t.castSucc → ℝ),
    μ ∈ discreteSimplex (S t.castSucc) → ν ∈ discreteSimplex (S t.castSucc) →
      0 ≤ ∑ x : S t.castSucc, (μ x - ν x) * (couplingCost t μ x - couplingCost t ν x))
  (hmono_g : ∀ (μ ν : S (Fin.last N) → ℝ),
    μ ∈ discreteSimplex (S (Fin.last N)) → ν ∈ discreteSimplex (S (Fin.last N)) →
      0 ≤ ∑ x : S (Fin.last N), (μ x - ν x) * (termCost μ x - termCost ν x))
  (hlip_c : ∀ (t : Fin N) (x : S t.castSucc), ∃ K : ℝ, 0 ≤ K ∧
    ∀ (μ : S t.castSucc → ℝ), μ ∈ discreteSimplex (S t.castSucc) →
    ∀ (ν : S t.castSucc → ℝ), ν ∈ discreteSimplex (S t.castSucc) →
      |couplingCost t μ x - couplingCost t ν x| ≤ K * ∑ y : S t.castSucc, |μ y - ν y|)
  (hlip_g : ∀ (x : S (Fin.last N)), ∃ K : ℝ, 0 ≤ K ∧
    ∀ (μ : S (Fin.last N) → ℝ), μ ∈ discreteSimplex (S (Fin.last N)) →
    ∀ (ν : S (Fin.last N) → ℝ), ν ∈ discreteSimplex (S (Fin.last N)) →
      |termCost μ x - termCost ν x| ≤ K * ∑ y : S (Fin.last N), |μ y - ν y|)
  {ε : ℝ} (hε : 0 < ε) {M₀ : S 0 → ℝ} (hM₀ : M₀ ∈ discreteSimplex (S 0))

include hP hmono_c hmono_g hlip_c hlip_g hε hM₀

/-- **Hadikhanloo–Silva residual convergence**: for separable Lasry–Lions monotone and
$L^1$-Lipschitz running and terminal costs at positive temperature `0 < ε`, the normalized $L^1$
residual along the Cesàro fictitious-play sequence converges to `0` from any admissible initial
flow `M₀bar`. -/
theorem tendsto_flowL1Residual_markovEntropicBestResponse
    {M₀bar : DiscreteFlow S} (hM₀bar : IsDiscreteFlow M₀bar) :
    let run := fun t μ x a ↦ actionCost t x a + couplingCost t μ x
    let br := markovEntropicBestResponse P run termCost ε M₀
    Tendsto (fun n : ℕ ↦ flowL1Residual br (fictitiousPlayAvg br M₀bar n)) atTop (𝓝 0) := by
  dsimp only
  let run := fun t μ x a ↦ actionCost t x a + couplingCost t μ x
  let br := markovEntropicBestResponse P run termCost ε M₀
  let Mbar := fictitiousPlayAvg br M₀bar
  let B (k : ℕ) := br (Mbar k)
  let π (k : ℕ) := markovEntropicPolicy P run termCost ε (Mbar k)
  have hbr_flow : ∀ M, IsDiscreteFlow M → IsDiscreteFlow (br M) :=
    fun M _ ↦ isDiscreteFlow_markovEntropicBestResponse hP run termCost ε hM₀ M
  have hMbar_flow (n : ℕ) := isDiscreteFlow_fictitiousPlayAvg hbr_flow hM₀bar n
  have hB_flow (n : ℕ) := hbr_flow _ (hMbar_flow n)
  have hπ_pol (n : ℕ) := isDiscretePolicy_markovEntropicPolicy P run termCost ε (Mbar n)
  have hMhat_flow (m : ℕ) := isDiscreteFlow_avgSeqFlow hB_flow m
  have hπhat_pol (m : ℕ) := isDiscretePolicy_avgSeqPolicy hB_flow hπ_pol m
  have hMhat_fwd (m : ℕ) : markovForwardFlow P M₀ (avgSeqPolicy B π m) = avgSeqFlow B m :=
    markovForwardFlow_avgSeqPolicy M₀ hB_flow hπ_pol
      (fun k ↦ markovEntropicBestResponse_def P run termCost ε M₀ (Mbar k)) m
  let Lc (t : Fin N) (x : S t.castSucc) := Classical.choose (hlip_c t x)
  let Lg (x : S (Fin.last N)) := Classical.choose (hlip_g x)
  have hLc_nn t x : 0 ≤ Lc t x := (Classical.choose_spec (hlip_c t x)).1
  have hLg_nn x : 0 ≤ Lg x := (Classical.choose_spec (hlip_g x)).1
  let Lmax : ℝ := (∑ t : Fin N, ∑ x : S t.castSucc, Lc t x) + ∑ x : S (Fin.last N), Lg x
  have hLmax_nn : 0 ≤ Lmax :=
    add_nonneg (Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun x _ ↦ hLc_nn t x)
      (Finset.sum_nonneg fun x _ ↦ hLg_nn x)
  have hMbar_sub_Mhat (m : ℕ) (t : Fin (N + 1)) (x : S t) :
      avgSeqFlow B m t x - Mbar (m + 1) t x =
        (1 / ((m : ℝ) + 2)) * (avgSeqFlow B m t x - M₀bar t x) := by
    have hsum := fictitiousPlayAvg_eq_sum br M₀bar (m + 1) t x
    simp only [fictitiousPlayBR_def] at hsum; dsimp only [Mbar, avgSeqFlow, B] at hsum ⊢
    rw [hsum, show ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 by push_cast; ring]
    field_simp [(by positivity : (m : ℝ) + 1 ≠ 0), (by positivity : (m : ℝ) + 2 ≠ 0)]; ring
  let e (m : ℕ) : ℝ :=
    totalEntropicCost run termCost ε (avgSeqFlow B m) (avgSeqPolicy B π m) (Mbar (m + 1)) -
      totalEntropicCost run termCost ε (B (m + 1)) (π (m + 1)) (Mbar (m + 1))
  have he_kl (m : ℕ) : e m = ε * ∑ t : Fin N, ∑ x : S t.castSucc,
      avgSeqFlow B m t.castSucc x *
        discreteKLDivergence (avgSeqPolicy B π m t x) (π (m + 1) t x) := by
    have hdiff :=
      markovEntropic_cost_diff_eq_kl P run termCost hε.ne' M₀ (hπhat_pol m) (Mbar (m + 1))
    rwa [hMhat_fwd m,
      ← totalEntropicCost_markovEntropicPolicy P run termCost hε.ne' M₀ (Mbar (m + 1))] at hdiff
  have he_nn (m : ℕ) : 0 ≤ e m := by
    rw [he_kl m]
    exact mul_nonneg hε.le (Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun x _ ↦
      mul_nonneg ((hMhat_flow m).nonneg t.castSucc x)
        (discreteKLDivergence_nonneg (isDiscretePolicy_iff.mp (hπhat_pol m) t x)
          (isDiscretePolicy_iff.mp (hπ_pol (m + 1)) t x)
          (markovEntropicPolicy_pos P run termCost ε (Mbar (m + 1)) t x)))
  let C : ℝ := 4 * ((N : ℝ) + 1) * Lmax + 16 * (N : ℝ) ^ 2 * ((N : ℝ) + 1) ^ 2 * Lmax ^ 2 / ε
  have hC_nn : 0 ≤ C := by positivity
  have he_step (m : ℕ) :
      e (m + 1) ≤ (((m : ℝ) + 1) / ((m : ℝ) + 2)) * e m + C / ((m : ℝ) + 3) ^ 2 := by
    let dC (t : Fin N) (x : S t.castSucc) :=
      couplingCost t (Mbar (m + 2) t.castSucc) x - couplingCost t (Mbar (m + 1) t.castSucc) x
    let dG (x : S (Fin.last N)) :=
      termCost (Mbar (m + 2) (Fin.last N)) x - termCost (Mbar (m + 1) (Fin.last N)) x
    have hcast3 : ((m + 1 : ℕ) : ℝ) + 2 = (m : ℝ) + 3 := by push_cast; ring
    have hpos3 : (m : ℝ) + 3 ≠ 0 := by positivity
    have hst (r : Fin (N + 1)) :=
      hcast3 ▸ sum_abs_fictitiousPlayAvg_succ_sub_le hbr_flow hM₀bar (m + 1) r
    have hΔc (t : Fin N) (x : S t.castSucc) : |dC t x| ≤ 2 * Lmax / ((m : ℝ) + 3) := by
      have hle : Lc t x ≤ Lmax :=
        ((Finset.single_le_sum (fun y _ ↦ hLc_nn t y) (Finset.mem_univ x)).trans
          (Finset.single_le_sum (f := fun s : Fin N ↦ ∑ y : S s.castSucc, Lc s y)
            (fun s _ ↦ Finset.sum_nonneg fun y _ ↦ hLc_nn s y) (Finset.mem_univ t))).trans
          (le_add_of_nonneg_right (Finset.sum_nonneg fun y _ ↦ hLg_nn y))
      exact ((Classical.choose_spec (hlip_c t x)).2 _
        (isDiscreteFlow_iff.mp (hMbar_flow (m + 2)) t.castSucc) _
        (isDiscreteFlow_iff.mp (hMbar_flow (m + 1)) t.castSucc)).trans <|
        (mul_le_mul hle (hst t.castSucc)
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hLmax_nn).trans_eq (by ring)
    have hΔg (x : S (Fin.last N)) : |dG x| ≤ 2 * Lmax / ((m : ℝ) + 3) := by
      have hle : Lg x ≤ Lmax :=
        (Finset.single_le_sum (fun y _ ↦ hLg_nn y) (Finset.mem_univ x)).trans
          (le_add_of_nonneg_left (Finset.sum_nonneg fun s _ ↦
            Finset.sum_nonneg fun y _ ↦ hLc_nn s y))
      exact ((Classical.choose_spec (hlip_g x)).2 _
        (isDiscreteFlow_iff.mp (hMbar_flow (m + 2)) (Fin.last N)) _
        (isDiscreteFlow_iff.mp (hMbar_flow (m + 1)) (Fin.last N))).trans <|
        (mul_le_mul hle (hst (Fin.last N))
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hLmax_nn).trans_eq (by ring)
    have hsub1 := totalEntropicCost_sub_of_separable actionCost couplingCost termCost ε
      (avgSeqFlow B (m + 1)) (hπhat_pol (m + 1)) (Mbar (m + 1)) (Mbar (m + 2))
    have hsub2 := totalEntropicCost_sub_of_separable actionCost couplingCost termCost ε
      (B (m + 2)) (hπ_pol (m + 2)) (Mbar (m + 1)) (Mbar (m + 2))
    have hopt : totalEntropicCost run termCost ε (B (m + 1)) (π (m + 1)) (Mbar (m + 1)) ≤
        totalEntropicCost run termCost ε (B (m + 2)) (π (m + 2)) (Mbar (m + 1)) := by
      rw [totalEntropicCost_markovEntropicPolicy P run termCost hε.ne' M₀ (Mbar (m + 1)),
        show B (m + 2) = markovForwardFlow P M₀ (π (m + 2)) from
          markovEntropicBestResponse_def P run termCost ε M₀ (Mbar (m + 2))]
      exact markovEntropicValue_le_totalEntropicCost hP run termCost hε hM₀ (hπ_pol (m + 2)) _
    have hcc := totalEntropicCost_avgSeq_succ_le run termCost hε hB_flow hπ_pol m (Mbar (m + 1))
    have he_pair : e (m + 1) ≤ (((m : ℝ) + 1) / ((m : ℝ) + 2)) * e m +
        costPairing (avgSeqFlow B (m + 1) - B (m + 2)) dC dG := by
      rw [costPairing_sub]
      have hwsum : ((m : ℝ) + 1) / ((m : ℝ) + 2) + 1 / ((m : ℝ) + 2) = 1 := by
        field_simp [(by positivity : (m : ℝ) + 2 ≠ 0)]; ring
      dsimp only [e, costPairing, dC, dG, run] at hsub1 hsub2 hopt hcc ⊢
      rw [show m + 1 + 1 = m + 2 from rfl]
      set Jm := totalEntropicCost (fun t μ x a ↦ actionCost t x a + couplingCost t μ x) termCost ε
        (B (m + 1)) (π (m + 1)) (Mbar (m + 1))
      linarith [show ((m : ℝ) + 1) / ((m : ℝ) + 2) * Jm + 1 / ((m : ℝ) + 2) * Jm = Jm by
        rw [← add_mul, hwsum, one_mul]]
    have hsplit : costPairing (avgSeqFlow B (m + 1) - B (m + 2)) dC dG =
        costPairing (avgSeqFlow B (m + 1) - Mbar (m + 2)) dC dG +
        costPairing (Mbar (m + 2) - B (m + 1)) dC dG +
        costPairing (B (m + 1) - B (m + 2)) dC dG := by
      rw [costPairing_sub, costPairing_sub, costPairing_sub, costPairing_sub]; ring
    have hP1 : costPairing (avgSeqFlow B (m + 1) - Mbar (m + 2)) dC dG ≤
        4 * ((N : ℝ) + 1) * Lmax / ((m : ℝ) + 3) ^ 2 := by
      have hW (t : Fin (N + 1)) :
          ∑ x : S t, |(avgSeqFlow B (m + 1) - Mbar (m + 2)) t x| ≤ 2 / ((m : ℝ) + 3) := by
        have hinv : (0 : ℝ) < 1 / ((m : ℝ) + 3) := by positivity
        simp_rw [Pi.sub_apply, show ∀ x, avgSeqFlow B (m + 1) t x - Mbar (m + 2) t x =
            (1 / ((m : ℝ) + 3)) * (avgSeqFlow B (m + 1) t x - M₀bar t x) from
          fun x ↦ by simpa only [hcast3] using hMbar_sub_Mhat (m + 1) t x,
          abs_mul, abs_of_pos hinv, ← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (sum_abs_sub_le_two_of_mem_discreteSimplex
          (isDiscreteFlow_iff.mp (hMhat_flow (m + 1)) t) (isDiscreteFlow_iff.mp hM₀bar t))
          hinv.le).trans_eq (by ring)
      exact (costPairing_le_of_bound (by positivity) hW hΔc hΔg).trans_eq
        (by field_simp [hpos3]; ring)
    have hP2 : costPairing (Mbar (m + 2) - B (m + 1)) dC dG ≤ 0 := by
      have hid (t : Fin (N + 1)) (x : S t) : Mbar (m + 2) t x - B (m + 1) t x =
            -(((m : ℝ) + 2) * (Mbar (m + 2) t x - Mbar (m + 1) t x)) := by
        have hs := fictitiousPlayAvg_succ_apply br M₀bar (m + 1) t x
        dsimp only [Mbar, B] at hs ⊢
        rw [show ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 by push_cast; ring, hcast3] at hs
        rw [hs]; field_simp [hpos3]; ring
      have hneg {t : Fin (N + 1)} (f : S t → ℝ)
          (hpos : 0 ≤ ∑ x : S t, (Mbar (m + 2) t x - Mbar (m + 1) t x) * f x) :
          ∑ x : S t, (Mbar (m + 2) t x - B (m + 1) t x) * f x ≤ 0 := by
        rw [show ∑ x : S t, (Mbar (m + 2) t x - B (m + 1) t x) * f x =
            -(((m : ℝ) + 2) * ∑ x : S t, (Mbar (m + 2) t x - Mbar (m + 1) t x) * f x) from by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun x _ ↦ by rw [hid t x]; ring, neg_nonpos]
        exact mul_nonneg (by positivity) hpos
      exact add_nonpos (Finset.sum_nonpos fun t _ ↦ hneg (dC t)
        (hmono_c t _ _ (isDiscreteFlow_iff.mp (hMbar_flow (m + 2)) t.castSucc)
          (isDiscreteFlow_iff.mp (hMbar_flow (m + 1)) t.castSucc)))
        (hneg dG (hmono_g _ _ (isDiscreteFlow_iff.mp (hMbar_flow (m + 2)) (Fin.last N))
          (isDiscreteFlow_iff.mp (hMbar_flow (m + 1)) (Fin.last N))))
    have hP3 : costPairing (B (m + 1) - B (m + 2)) dC dG ≤
        (16 * (N : ℝ) ^ 2 * ((N : ℝ) + 1) ^ 2 * Lmax ^ 2 / ε) / ((m : ℝ) + 3) ^ 2 := by
      have hsq := symmetrized_kl_pairing_le_sq hP actionCost couplingCost termCost hε hM₀
        (Mbar (m + 1)) (Mbar (m + 2)) (by positivity : (0 : ℝ) ≤ 2 * Lmax / ((m : ℝ) + 3))
        hΔc hΔg
      dsimp only at hsq; exact hsq.trans_eq (by field_simp [hpos3, hε.ne']; ring)
    have hC_eq : 4 * ((N : ℝ) + 1) * Lmax / ((m : ℝ) + 3) ^ 2 +
        (16 * (N : ℝ) ^ 2 * ((N : ℝ) + 1) ^ 2 * Lmax ^ 2 / ε) / ((m : ℝ) + 3) ^ 2 =
        C / ((m : ℝ) + 3) ^ 2 := by dsimp only [C]; ring
    linarith [he_pair, hsplit, hP1, hP2, hP3, hC_eq]
  have htele (m : ℕ) :
      ((m : ℝ) + 1) * e m ≤ e 0 + C * ∑ k ∈ Finset.range m, (1 / ((k : ℝ) + 3)) := by
    induction m with
    | zero => simp
    | succ k ih =>
      have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hpos3 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
      have hmul := mul_le_mul_of_nonneg_left (he_step k) hk2_pos.le
      have hcoef : ((k : ℝ) + 2) * (((k : ℝ) + 1) / ((k : ℝ) + 2) * e k) =
          ((k : ℝ) + 1) * e k := by field_simp [hk2_pos.ne']
      have hle : ((k : ℝ) + 2) / ((k : ℝ) + 3) ^ 2 ≤ 1 / ((k : ℝ) + 3) := by
        rw [div_le_div_iff₀ (pow_pos hpos3 2) hpos3]; nlinarith
      have hrem : ((k : ℝ) + 2) * (C / ((k : ℝ) + 3) ^ 2) ≤ C * (1 / ((k : ℝ) + 3)) :=
        (by ring : ((k : ℝ) + 2) * (C / ((k : ℝ) + 3) ^ 2) =
          C * (((k : ℝ) + 2) / ((k : ℝ) + 3) ^ 2)) ▸ mul_le_mul_of_nonneg_left hle hC_nn
      push_cast; rw [Finset.sum_range_succ, mul_add] at *; linarith
  have he_tendsto : Tendsto e atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ e 0 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun m : ℕ ↦ C * ((1 / ((m : ℝ) + 1)) *
        ∑ k ∈ Finset.range m, (1 / ((k : ℝ) + 3)))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul tendsto_harmonic_cesaro
    refine squeeze_zero he_nn (fun m ↦ ?_) (by simpa only [add_zero] using h1.add h2)
    calc e m = (1 / ((m : ℝ) + 1)) * (((m : ℝ) + 1) * e m) := by
          field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]
      _ ≤ (1 / ((m : ℝ) + 1)) * (e 0 + C * ∑ k ∈ Finset.range m, (1 / ((k : ℝ) + 3))) :=
          mul_le_mul_of_nonneg_left (htele m) (by positivity)
      _ = _ := by ring
  rw [← tendsto_add_atTop_iff_nat 1]
  change Tendsto (fun m : ℕ ↦ flowL1Residual br (Mbar (m + 1))) atTop (𝓝 0)
  refine squeeze_zero
    (g := fun m : ℕ ↦ 2 * (N : ℝ) * Real.sqrt (e m / ε) + 2 / ((m : ℝ) + 2))
    (fun m ↦ flowL1Residual_nonneg br (Mbar (m + 1))) (fun m ↦ ?_) ?_
  · rw [flowL1Residual_def]
    have hslice (t : Fin (N + 1)) : ∑ x : S t, |B (m + 1) t x - Mbar (m + 1) t x| ≤
          2 * (N : ℝ) * Real.sqrt (e m / ε) + 2 / ((m : ℝ) + 2) := by
      have htri : ∑ x : S t, |B (m + 1) t x - Mbar (m + 1) t x| ≤
          (∑ x : S t, |avgSeqFlow B m t x - B (m + 1) t x|) +
            ∑ x : S t, |avgSeqFlow B m t x - Mbar (m + 1) t x| := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun x _ ↦ by
          rw [abs_sub_comm (avgSeqFlow B m t x)]; exact abs_sub_le _ _ _
      have h1 : ∑ x : S t, |avgSeqFlow B m t x - B (m + 1) t x| ≤
          2 * (N : ℝ) * Real.sqrt (e m / ε) := by
        have hkl := sum_abs_markovForwardFlow_sub_le_sqrt_kl hP hM₀ (hπhat_pol m) (hπ_pol (m + 1))
          (markovEntropicPolicy_pos P run termCost ε (Mbar (m + 1))) t
        rw [hMhat_fwd m, show ∑ s : Fin N, ∑ x : S s.castSucc, avgSeqFlow B m s.castSucc x *
            discreteKLDivergence (avgSeqPolicy B π m s x) (π (m + 1) s x) = e m / ε from by
              rw [he_kl m, mul_div_cancel_left₀ _ hε.ne']] at hkl
        have htN : (t.val : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ t.isLt)
        have hkl' : ∑ x : S t, |avgSeqFlow B m t x - B (m + 1) t x| ≤
            2 * (t.val : ℝ) * Real.sqrt (e m / ε) := by
          simpa only [B, br, markovEntropicBestResponse_def] using hkl
        exact hkl'.trans (by gcongr)
      have h2 : ∑ x : S t, |avgSeqFlow B m t x - Mbar (m + 1) t x| ≤ 2 / ((m : ℝ) + 2) := by
        have hpos2 : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
        simp_rw [hMbar_sub_Mhat m t, abs_mul, abs_of_pos hpos2, ← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (sum_abs_sub_le_two_of_mem_discreteSimplex
          (isDiscreteFlow_iff.mp (hMhat_flow m) t) (isDiscreteFlow_iff.mp hM₀bar t))
          hpos2.le).trans_eq (by ring)
      linarith
    calc (1 / ((N : ℝ) + 1)) * ∑ t : Fin (N + 1), ∑ x : S t, |B (m + 1) t x - Mbar (m + 1) t x|
        ≤ (1 / ((N : ℝ) + 1)) * ∑ _t : Fin (N + 1),
            (2 * (N : ℝ) * Real.sqrt (e m / ε) + 2 / ((m : ℝ) + 2)) := by
          gcongr with t _; exact hslice t
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; field_simp [(by positivity : (N : ℝ) + 1 ≠ 0)]
  · have hdiv : Tendsto (fun m : ℕ ↦ e m / ε) atTop (𝓝 0) := by
      simpa only [zero_div] using he_tendsto.div_const ε
    have hs : Tendsto (fun m : ℕ ↦ Real.sqrt (e m / ε)) atTop (𝓝 0) := by
      have ht := (Real.continuous_sqrt.tendsto 0).comp hdiv
      rwa [Real.sqrt_zero] at ht
    have h1 : Tendsto (fun m : ℕ ↦ 2 * (N : ℝ) * Real.sqrt (e m / ε)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := 2 * (N : ℝ))).mul hs
    have h2 : Tendsto (fun m : ℕ ↦ (2 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [add_zero] using h1.add h2

/-- **Hadikhanloo–Silva convergence of Cesàro averages**: under Lasry–Lions monotonicity and
$L^1$-Lipschitz continuity at positive temperature `0 < ε`, the zero-indexed Cesàro fictitious-play
sequence `fictitiousPlayAvg br M₀bar` converges to the unique equilibrium `Mstar`. -/
theorem tendsto_fictitiousPlayAvg_markovEntropicBestResponse
    {Mstar : DiscreteFlow S}
    (hfix : markovEntropicBestResponse P
      (fun t μ x a ↦ actionCost t x a + couplingCost t μ x) termCost ε M₀ Mstar = Mstar)
    {M₀bar : DiscreteFlow S} (hM₀bar : IsDiscreteFlow M₀bar) :
    let run := fun t μ x a ↦ actionCost t x a + couplingCost t μ x
    let br := markovEntropicBestResponse P run termCost ε M₀
    Tendsto (fictitiousPlayAvg br M₀bar) atTop (𝓝 Mstar) := by
  dsimp only
  let run := fun t μ x a ↦ actionCost t x a + couplingCost t μ x
  let br := markovEntropicBestResponse P run termCost ε M₀
  have hbr_flow : ∀ M, IsDiscreteFlow M → IsDiscreteFlow (br M) :=
    fun M _ ↦ isDiscreteFlow_markovEntropicBestResponse hP run termCost ε hM₀ M
  have hbr_cont : ContinuousOn br {M : DiscreteFlow S | IsDiscreteFlow M} :=
    continuousOn_markovEntropicBestResponse P run termCost
      (fun t x _ ↦ continuousOn_const.add (continuousOn_of_l1_lipschitz (hlip_c t x)))
      (fun x ↦ continuousOn_of_l1_lipschitz (hlip_g x)) ε M₀
  have hres_cont := continuousOn_flowL1Residual hbr_cont
  have hres_lim := tendsto_flowL1Residual_markovEntropicBestResponse hP actionCost couplingCost
    termCost hmono_c hmono_g hlip_c hlip_g hε hM₀ hM₀bar
  have hall (n : ℕ) := isDiscreteFlow_fictitiousPlayAvg hbr_flow hM₀bar n
  refine (isCompact_isDiscreteFlow S).tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall hall) fun y hy_mem hy ↦ ?_
  have hmem : map (fictitiousPlayAvg br M₀bar) atTop ≤ 𝓟 {M : DiscreteFlow S | IsDiscreteFlow M} :=
    tendsto_principal.mpr (Eventually.of_forall hall)
  have hy_w : (𝓝[{M | IsDiscreteFlow M}] y ⊓ map (fictitiousPlayAvg br M₀bar) atTop).NeBot := by
    rwa [nhdsWithin, inf_assoc, inf_eq_right.mpr hmem]
  have hne : (𝓝 (flowL1Residual br y) ⊓ 𝓝 (0 : ℝ)).NeBot :=
    (hy_w.map (flowL1Residual br)).mono <| Filter.map_inf_le.trans <|
      inf_le_inf (hres_cont y hy_mem).tendsto (by rwa [Filter.map_map])
  exact markovEntropicBestResponse_eq_of_lasryLions actionCost couplingCost termCost hP
    hmono_c hmono_g hε hM₀ ((flowL1Residual_eq_zero_iff br y).mp (eq_of_nhds_neBot hne)) hfix

/-- One-indexed Hadikhanloo–Silva convergence: `fictitiousPlayOneIndexedAvg br M₀bar → Mstar`. -/
theorem tendsto_fictitiousPlayOneIndexedAvg_markovEntropicBestResponse
    {Mstar : DiscreteFlow S}
    (hfix : markovEntropicBestResponse P
      (fun t μ x a ↦ actionCost t x a + couplingCost t μ x) termCost ε M₀ Mstar = Mstar)
    {M₀bar : DiscreteFlow S} (hM₀bar : IsDiscreteFlow M₀bar) :
    let run := fun t μ x a ↦ actionCost t x a + couplingCost t μ x
    let br := markovEntropicBestResponse P run termCost ε M₀
    Tendsto (fictitiousPlayOneIndexedAvg br M₀bar) atTop (𝓝 Mstar) := by
  dsimp only; rw [← tendsto_add_atTop_iff_nat 1]
  exact tendsto_fictitiousPlayAvg_markovEntropicBestResponse hP actionCost couplingCost termCost
    hmono_c hmono_g hlip_c hlip_g hε hM₀ hfix hM₀bar

/-- Convergence of the best-response iterates `fictitiousPlayBR br M₀bar → Mstar`. -/
theorem tendsto_fictitiousPlayBR_markovEntropicBestResponse
    {Mstar : DiscreteFlow S}
    (hfix : markovEntropicBestResponse P
      (fun t μ x a ↦ actionCost t x a + couplingCost t μ x) termCost ε M₀ Mstar = Mstar)
    {M₀bar : DiscreteFlow S} (hM₀bar : IsDiscreteFlow M₀bar) :
    let run := fun t μ x a ↦ actionCost t x a + couplingCost t μ x
    let br := markovEntropicBestResponse P run termCost ε M₀
    Tendsto (fictitiousPlayBR br M₀bar) atTop (𝓝 Mstar) := by
  dsimp only
  let run := fun t μ x a ↦ actionCost t x a + couplingCost t μ x
  let br := markovEntropicBestResponse P run termCost ε M₀
  have hbr_flow : ∀ M, IsDiscreteFlow M → IsDiscreteFlow (br M) :=
    fun M _ ↦ isDiscreteFlow_markovEntropicBestResponse hP run termCost ε hM₀ M
  have hMstar : IsDiscreteFlow Mstar :=
    hfix ▸ isDiscreteFlow_markovEntropicBestResponse hP run termCost ε hM₀ Mstar
  have hbr_cont : ContinuousOn br {M : DiscreteFlow S | IsDiscreteFlow M} :=
    continuousOn_markovEntropicBestResponse P run termCost
      (fun t x _ ↦ continuousOn_const.add (continuousOn_of_l1_lipschitz (hlip_c t x)))
      (fun x ↦ continuousOn_of_l1_lipschitz (hlip_g x)) ε M₀
  have havg := tendsto_fictitiousPlayAvg_markovEntropicBestResponse hP actionCost couplingCost
    termCost hmono_c hmono_g hlip_c hlip_g hε hM₀ hfix hM₀bar
  have ht := (hbr_cont Mstar hMstar).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ havg
      (Eventually.of_forall fun n ↦ isDiscreteFlow_fictitiousPlayAvg hbr_flow hM₀bar n))
  rw [show br Mstar = Mstar from hfix] at ht; exact ht

end Convergence

end HadikhanlooSilva

/-! ### Symmetric Positive Semidefinite Kernel Couplings and $O(1/n)$ Quadratic Lyapunov Decay -/

section SymmPSDKernel

private lemma bilin_quad_expand {α : Type*} [Fintype α] (K : α → α → ℝ)
    (hsym : ∀ x y, K x y = K y x) (u d : α → ℝ) (a : ℝ) :
    ∑ x : α, ∑ y : α, (u x + a * d x) * K x y * (u y + a * d y) =
      (∑ x : α, ∑ y : α, u x * K x y * u y) +
      2 * a * (∑ x : α, ∑ y : α, d x * K x y * u y) +
      a ^ 2 * (∑ x : α, ∑ y : α, d x * K x y * d y) := by
  have hsym_sum : ∑ x : α, ∑ y : α, u x * K x y * d y = ∑ x : α, ∑ y : α, d x * K x y * u y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by rw [hsym y x]; ring
  have hexp (x y : α) : (u x + a * d x) * K x y * (u y + a * d y) =
      u x * K x y * u y + a * (u x * K x y * d y) + a * (d x * K x y * u y) +
        a ^ 2 * (d x * K x y * d y) := by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hsym_sum]; ring

private lemma bilin_quad_sub_split {α : Type*} [Fintype α] (K : α → α → ℝ) (b m s : α → ℝ) :
    ∑ x : α, ∑ y : α, (b x - m x) * K x y * (m y - s y) =
      (∑ x : α, ∑ y : α, (b x - s x) * K x y * (m y - s y)) -
      ∑ x : α, ∑ y : α, (m x - s x) * K x y * (m y - s y) := by
  simp only [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma bilin_quad_le_sum_abs {α : Type*} [Fintype α] (K : α → α → ℝ) (u : α → ℝ)
    (hu : ∀ x, |u x| ≤ 1) :
    ∑ x : α, ∑ y : α, u x * K x y * u y ≤ ∑ x : α, ∑ y : α, |K x y| :=
  Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
    calc u x * K x y * u y ≤ |u x * K x y * u y| := le_abs_self _
      _ = |u x| * |K x y| * |u y| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * |K x y| * 1 := mul_le_mul (mul_le_mul_of_nonneg_right (hu x) (abs_nonneg _))
            (hu y) (abs_nonneg _) (by positivity)
      _ = |K x y| := by ring

private lemma bilin_coupling_eq {α : Type*} [Fintype α] (K : α → α → ℝ) (c₀ : α → ℝ)
    (b m s : α → ℝ) :
    ∑ x : α, (b x - s x) * ((c₀ x + ∑ y : α, K x y * m y) - (c₀ x + ∑ y : α, K x y * s y)) =
      ∑ x : α, ∑ y : α, (b x - s x) * K x y * (m y - s y) :=
  Finset.sum_congr rfl fun x _ ↦ by
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma kernel_coupling_lipschitz {α : Type*} [Fintype α] (K : α → α → ℝ) (c₀ : α → ℝ)
    (x : α) : ∃ L : ℝ, 0 ≤ L ∧ ∀ (μ : α → ℝ), μ ∈ discreteSimplex α →
      ∀ (ν : α → ℝ), ν ∈ discreteSimplex α →
        |(c₀ x + ∑ y : α, K x y * μ y) - (c₀ x + ∑ y : α, K x y * ν y)| ≤
          L * ∑ y : α, |μ y - ν y| := by
  refine ⟨∑ y : α, |K x y|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun μ _ ν _ ↦ ?_⟩
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  calc |∑ y : α, (K x y * μ y - K x y * ν y)|
      ≤ ∑ y : α, |K x y * μ y - K x y * ν y| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y : α, |K x y| * |μ y - ν y| :=
        Finset.sum_congr rfl fun y _ ↦ by rw [← mul_sub, abs_mul]
    _ ≤ ∑ y : α, (∑ z : α, |K x z|) * |μ y - ν y| := Finset.sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun z _ ↦ abs_nonneg (K x z)) (Finset.mem_univ y)) (abs_nonneg _)
    _ = (∑ z : α, |K x z|) * ∑ y : α, |μ y - ν y| := (Finset.mul_sum ..).symm

private lemma kernel_coupling_monotone {α : Type*} [Fintype α] (K : α → α → ℝ) (c₀ : α → ℝ)
    (hpsd : ∀ u : α → ℝ, 0 ≤ ∑ x : α, ∑ y : α, u x * K x y * u y) (μ ν : α → ℝ) :
    0 ≤ ∑ x : α, (μ x - ν x) * ((c₀ x + ∑ y : α, K x y * μ y) - (c₀ x + ∑ y : α, K x y * ν y)) := by
  rw [bilin_coupling_eq]; exact hpsd (fun x ↦ μ x - ν x)

variable {N : ℕ} {S : Fin (N + 1) → Type*} [∀ t, Fintype (S t)]

/-- Quadratic energy functional associated with running kernels `Kc` and terminal kernel `Kg`. -/
def kernelQuadraticEnergy (Kc : (t : Fin N) → S t.castSucc → S t.castSucc → ℝ)
    (Kg : S (Fin.last N) → S (Fin.last N) → ℝ) (u : DiscreteFlow S) : ℝ :=
  (∑ t : Fin N, ∑ x : S t.castSucc, ∑ y : S t.castSucc,
      u t.castSucc x * Kc t x y * u t.castSucc y) +
    ∑ x : S (Fin.last N), ∑ y : S (Fin.last N), u (Fin.last N) x * Kg x y * u (Fin.last N) y

lemma kernelQuadraticEnergy_def (Kc : (t : Fin N) → S t.castSucc → S t.castSucc → ℝ)
    (Kg : S (Fin.last N) → S (Fin.last N) → ℝ) (u : DiscreteFlow S) :
    kernelQuadraticEnergy Kc Kg u =
      (∑ t : Fin N, ∑ x : S t.castSucc, ∑ y : S t.castSucc,
          u t.castSucc x * Kc t x y * u t.castSucc y) +
        ∑ x : S (Fin.last N), ∑ y : S (Fin.last N), u (Fin.last N) x * Kg x y * u (Fin.last N) y :=
  by rfl

section KernelConvergence

variable {A : (t : Fin N) → S t.castSucc → Type*} [∀ t x, Fintype (A t x)] [∀ t x, Nonempty (A t x)]
  {P : (t : Fin N) → (x : S t.castSucc) → A t x → S t.succ → ℝ}
  (hP : IsMarkovTransitionKernel P)
  (actionCost : (t : Fin N) → (x : S t.castSucc) → A t x → ℝ)
  (c₀ : (t : Fin N) → S t.castSucc → ℝ) (Kc : (t : Fin N) → S t.castSucc → S t.castSucc → ℝ)
  (g₀ : S (Fin.last N) → ℝ) (Kg : S (Fin.last N) → S (Fin.last N) → ℝ)
  (hpsd_c : ∀ (t : Fin N) (u : S t.castSucc → ℝ),
    0 ≤ ∑ x : S t.castSucc, ∑ y : S t.castSucc, u x * Kc t x y * u y)
  (hpsd_g : ∀ u : S (Fin.last N) → ℝ,
    0 ≤ ∑ x : S (Fin.last N), ∑ y : S (Fin.last N), u x * Kg x y * u y)
  {ε : ℝ} (hε : 0 < ε) {M₀ : S 0 → ℝ} (hM₀ : M₀ ∈ discreteSimplex (S 0))

include hP hpsd_c hpsd_g hε hM₀

/-- Sharp $O(1/n)$ quadratic Lyapunov decay for symmetric PSD bilinear kernel couplings:
`(n + 1)^2 * Q(M̄ⁿ - M*) ≤ Q(M̄⁰ - M*) + n * C` with
`C = ∑_t ∑_x ∑_y |Kc t x y| + ∑_x ∑_y |Kg x y|`. -/
theorem quadraticLyapunov_fictitiousPlayAvg_le
    (hsym_c : ∀ t x y, Kc t x y = Kc t y x) (hsym_g : ∀ x y, Kg x y = Kg y x)
    {Mstar : DiscreteFlow S}
    (hfix : markovEntropicBestResponse P
      (fun t μ x a ↦ actionCost t x a + (c₀ t x + ∑ y : S t.castSucc, Kc t x y * μ y))
      (fun μ x ↦ g₀ x + ∑ y : S (Fin.last N), Kg x y * μ y) ε M₀ Mstar = Mstar)
    {M₀bar : DiscreteFlow S} (hM₀bar : IsDiscreteFlow M₀bar) (n : ℕ) :
    let run := fun t μ x a ↦ actionCost t x a + (c₀ t x + ∑ y : S t.castSucc, Kc t x y * μ y)
    let term := fun μ x ↦ g₀ x + ∑ y : S (Fin.last N), Kg x y * μ y
    let br := markovEntropicBestResponse P run term ε M₀
    let C : ℝ := (∑ t : Fin N, ∑ x : S t.castSucc, ∑ y : S t.castSucc, |Kc t x y|) +
      ∑ x : S (Fin.last N), ∑ y : S (Fin.last N), |Kg x y|
    ((n : ℝ) + 1) ^ 2 * kernelQuadraticEnergy Kc Kg (fictitiousPlayAvg br M₀bar n - Mstar) ≤
      kernelQuadraticEnergy Kc Kg (M₀bar - Mstar) + (n : ℝ) * C := by
  dsimp only
  let coup t (μ : S t.castSucc → ℝ) x := c₀ t x + ∑ y : S t.castSucc, Kc t x y * μ y
  let term (μ : S (Fin.last N) → ℝ) x := g₀ x + ∑ y : S (Fin.last N), Kg x y * μ y
  let run t μ x a := actionCost t x a + coup t μ x
  let br := markovEntropicBestResponse P run term ε M₀
  let C : ℝ := (∑ t : Fin N, ∑ x : S t.castSucc, ∑ y : S t.castSucc, |Kc t x y|) +
    ∑ x : S (Fin.last N), ∑ y : S (Fin.last N), |Kg x y|
  have hbr_flow : ∀ M, IsDiscreteFlow M → IsDiscreteFlow (br M) :=
    fun M _ ↦ isDiscreteFlow_markovEntropicBestResponse hP run term ε hM₀ M
  have hQ_nn (u : DiscreteFlow S) : 0 ≤ kernelQuadraticEnergy Kc Kg u :=
    add_nonneg (Finset.sum_nonneg fun t _ ↦ hpsd_c t (u t.castSucc)) (hpsd_g (u (Fin.last N)))
  induction n with
  | zero => simp
  | succ k ih =>
    let Mcur := fictitiousPlayAvg br M₀bar k; let Bcur := br Mcur
    have hMcur := isDiscreteFlow_fictitiousPlayAvg hbr_flow hM₀bar k
    have hBcur := hbr_flow _ hMcur
    set α : ℝ := 1 / ((k : ℝ) + 2)
    have hstep_u (t : Fin (N + 1)) (x : S t) :
        (fictitiousPlayAvg br M₀bar (k + 1) - Mstar) t x =
          (Mcur - Mstar) t x + α * (Bcur - Mcur) t x := by
      simp only [Pi.sub_apply]; linarith [fictitiousPlayAvg_succ_sub_eq br M₀bar k t x]
    let cross : ℝ :=
      (∑ t : Fin N, ∑ x : S t.castSucc, ∑ y : S t.castSucc,
        (Bcur t.castSucc x - Mstar t.castSucc x) * Kc t x y *
          (Mcur t.castSucc y - Mstar t.castSucc y)) +
      ∑ x : S (Fin.last N), ∑ y : S (Fin.last N),
        (Bcur (Fin.last N) x - Mstar (Fin.last N) x) * Kg x y *
          (Mcur (Fin.last N) y - Mstar (Fin.last N) y)
    have hQ_exp : kernelQuadraticEnergy Kc Kg (fictitiousPlayAvg br M₀bar (k + 1) - Mstar) =
        (1 - 2 * α) * kernelQuadraticEnergy Kc Kg (Mcur - Mstar) + 2 * α * cross +
        α ^ 2 * kernelQuadraticEnergy Kc Kg (Bcur - Mcur) := by
      simp only [kernelQuadraticEnergy_def, cross]
      have h1 (t : Fin N) := by
        simpa only [← hstep_u t.castSucc] using bilin_quad_expand (Kc t) (hsym_c t)
          ((Mcur - Mstar) t.castSucc) ((Bcur - Mcur) t.castSucc) α
      have h2 := by
        simpa only [← hstep_u (Fin.last N)] using
          bilin_quad_expand Kg hsym_g ((Mcur - Mstar) (Fin.last N)) ((Bcur - Mcur) (Fin.last N)) α
      rw [h2]; simp_rw [h1]; simp only [Pi.sub_apply]
      simp_rw [bilin_quad_sub_split]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    have hanti : cross ≤ 0 := by
      have ha := markovEntropic_symmetrized_coupling_le_zero actionCost coup term hP hε hM₀
        Mcur Mstar
      dsimp only at ha
      rw [show markovEntropicBestResponse P run term ε M₀ Mstar = Mstar from hfix] at ha
      dsimp only [coup, term] at ha; simpa only [cross, bilin_coupling_eq] using ha
    have hbdC : kernelQuadraticEnergy Kc Kg (Bcur - Mcur) ≤ C := by
      have hunit (t : Fin (N + 1)) (x : S t) : |(Bcur - Mcur) t x| ≤ 1 := by
        have h1 := mem_Icc_of_mem_discreteSimplex (isDiscreteFlow_iff.mp hBcur t) x
        have h2 := mem_Icc_of_mem_discreteSimplex (isDiscreteFlow_iff.mp hMcur t) x
        simp only [Pi.sub_apply, abs_le]; exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
      exact add_le_add
        (Finset.sum_le_sum fun t _ ↦ bilin_quad_le_sum_abs (Kc t) _ (hunit t.castSucc))
        (bilin_quad_le_sum_abs Kg _ (hunit (Fin.last N)))
    have hstep_E : kernelQuadraticEnergy Kc Kg (fictitiousPlayAvg br M₀bar (k + 1) - Mstar) ≤
        (1 - 2 * α) * kernelQuadraticEnergy Kc Kg (Mcur - Mstar) + α ^ 2 * C := by
      nlinarith [hQ_exp, hanti, hbdC, sq_nonneg α, (by positivity : 0 < α)]
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hstep_E (sq_nonneg ((k : ℝ) + 2))
    rw [mul_add, ← mul_assoc, ← mul_assoc,
      show ((k : ℝ) + 2) ^ 2 * (1 - 2 * α) = ((k : ℝ) + 1) ^ 2 - 1 by
        dsimp only [α]; field_simp [hk2]; ring,
      show ((k : ℝ) + 2) ^ 2 * α ^ 2 = 1 by dsimp only [α]; field_simp [hk2], one_mul] at hmul
    have hEnn := hQ_nn (Mcur - Mstar)
    push_cast; linarith [show ((k : ℝ) + 1) ^ 2 * kernelQuadraticEnergy Kc Kg (Mcur - Mstar) ≤
      kernelQuadraticEnergy Kc Kg (M₀bar - Mstar) + (k : ℝ) * C from ih]

/-- Residual convergence for symmetric PSD bilinear kernel couplings. -/
theorem tendsto_flowL1Residual_of_symmPSDKernel
    {M₀bar : DiscreteFlow S} (hM₀bar : IsDiscreteFlow M₀bar) :
    let run := fun t μ x a ↦ actionCost t x a + (c₀ t x + ∑ y : S t.castSucc, Kc t x y * μ y)
    let term := fun μ x ↦ g₀ x + ∑ y : S (Fin.last N), Kg x y * μ y
    let br := markovEntropicBestResponse P run term ε M₀
    Tendsto (fun n : ℕ ↦ flowL1Residual br (fictitiousPlayAvg br M₀bar n)) atTop (𝓝 0) :=
  tendsto_flowL1Residual_markovEntropicBestResponse hP actionCost _ _
    (fun t μ ν _ _ ↦ kernel_coupling_monotone (Kc t) (c₀ t) (hpsd_c t) μ ν)
    (fun μ ν _ _ ↦ kernel_coupling_monotone Kg g₀ hpsd_g μ ν)
    (fun t x ↦ kernel_coupling_lipschitz (Kc t) (c₀ t) x)
    (fun x ↦ kernel_coupling_lipschitz Kg g₀ x) hε hM₀ hM₀bar

/-- Convergence of zero-indexed Cesàro averages for symmetric PSD bilinear kernel couplings. -/
theorem tendsto_fictitiousPlayAvg_of_symmPSDKernel {Mstar : DiscreteFlow S}
    (hfix : markovEntropicBestResponse P
      (fun t μ x a ↦ actionCost t x a + (c₀ t x + ∑ y : S t.castSucc, Kc t x y * μ y))
      (fun μ x ↦ g₀ x + ∑ y : S (Fin.last N), Kg x y * μ y) ε M₀ Mstar = Mstar)
    {M₀bar : DiscreteFlow S} (hM₀bar : IsDiscreteFlow M₀bar) :
    let run := fun t μ x a ↦ actionCost t x a + (c₀ t x + ∑ y : S t.castSucc, Kc t x y * μ y)
    let term := fun μ x ↦ g₀ x + ∑ y : S (Fin.last N), Kg x y * μ y
    let br := markovEntropicBestResponse P run term ε M₀
    Tendsto (fictitiousPlayAvg br M₀bar) atTop (𝓝 Mstar) :=
  tendsto_fictitiousPlayAvg_markovEntropicBestResponse hP actionCost _ _
    (fun t μ ν _ _ ↦ kernel_coupling_monotone (Kc t) (c₀ t) (hpsd_c t) μ ν)
    (fun μ ν _ _ ↦ kernel_coupling_monotone Kg g₀ hpsd_g μ ν)
    (fun t x ↦ kernel_coupling_lipschitz (Kc t) (c₀ t) x)
    (fun x ↦ kernel_coupling_lipschitz Kg g₀ x) hε hM₀ hfix hM₀bar

/-- Convergence of one-indexed Cesàro averages for symmetric PSD bilinear kernel couplings. -/
theorem tendsto_fictitiousPlayOneIndexedAvg_of_symmPSDKernel {Mstar : DiscreteFlow S}
    (hfix : markovEntropicBestResponse P
      (fun t μ x a ↦ actionCost t x a + (c₀ t x + ∑ y : S t.castSucc, Kc t x y * μ y))
      (fun μ x ↦ g₀ x + ∑ y : S (Fin.last N), Kg x y * μ y) ε M₀ Mstar = Mstar)
    {M₀bar : DiscreteFlow S} (hM₀bar : IsDiscreteFlow M₀bar) :
    let run := fun t μ x a ↦ actionCost t x a + (c₀ t x + ∑ y : S t.castSucc, Kc t x y * μ y)
    let term := fun μ x ↦ g₀ x + ∑ y : S (Fin.last N), Kg x y * μ y
    let br := markovEntropicBestResponse P run term ε M₀
    Tendsto (fictitiousPlayOneIndexedAvg br M₀bar) atTop (𝓝 Mstar) := by
  dsimp only; rw [← tendsto_add_atTop_iff_nat 1]
  exact tendsto_fictitiousPlayAvg_of_symmPSDKernel hP actionCost c₀ Kc g₀ Kg
    hpsd_c hpsd_g hε hM₀ hfix hM₀bar

/-- Convergence of best-response iterates for symmetric PSD bilinear kernel couplings. -/
theorem tendsto_fictitiousPlayBR_of_symmPSDKernel {Mstar : DiscreteFlow S}
    (hfix : markovEntropicBestResponse P
      (fun t μ x a ↦ actionCost t x a + (c₀ t x + ∑ y : S t.castSucc, Kc t x y * μ y))
      (fun μ x ↦ g₀ x + ∑ y : S (Fin.last N), Kg x y * μ y) ε M₀ Mstar = Mstar)
    {M₀bar : DiscreteFlow S} (hM₀bar : IsDiscreteFlow M₀bar) :
    let run := fun t μ x a ↦ actionCost t x a + (c₀ t x + ∑ y : S t.castSucc, Kc t x y * μ y)
    let term := fun μ x ↦ g₀ x + ∑ y : S (Fin.last N), Kg x y * μ y
    let br := markovEntropicBestResponse P run term ε M₀
    Tendsto (fictitiousPlayBR br M₀bar) atTop (𝓝 Mstar) :=
  tendsto_fictitiousPlayBR_markovEntropicBestResponse hP actionCost _ _
    (fun t μ ν _ _ ↦ kernel_coupling_monotone (Kc t) (c₀ t) (hpsd_c t) μ ν)
    (fun μ ν _ _ ↦ kernel_coupling_monotone Kg g₀ hpsd_g μ ν)
    (fun t x ↦ kernel_coupling_lipschitz (Kc t) (c₀ t) x)
    (fun x ↦ kernel_coupling_lipschitz Kg g₀ x) hε hM₀ hfix hM₀bar

end KernelConvergence

end SymmPSDKernel

end PaperLib.ProbabilityTheory
