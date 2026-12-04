/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.InfimalConvolution
public import PaperLib.Optimization.QuasiFejer.QuasiFejer

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded

/-!
# Inexact Proximal Point Algorithm, Banert's Convergence Lemma, and Three- and Four-Point Bounds

This module develops inner-product and proximal-point tools underlying convergence proofs for
augmented Lagrangian and proximal splitting schemes:

1. **Four-point and three-point inequalities**: the exact Euclidean/Hilbert parallelogram identity
   `four_point_norm_sq_add_norm_sq_eq`, the four-point norm-square inequality
   `four_point_norm_sq_le`, and the proximal three-point inequalities `three_point_proximalMap_le`
   and `three_point_proximalMap_toReal_le`.
2. **Banert's accumulation-point convergence lemma**:
   `tendsto_of_forall_tendsto_norm_sub_of_acc_subset` establishing full norm convergence on proper
   normed spaces whenever `‖y k - z‖` converges for every `z ∈ Y` and every accumulation point of
   `y` lies in `Y`.
3. **Inexact proximal point algorithm (`PaperLib.Optimization.inexactProx`,
   `PaperLib.Optimization.IsInexactPPASeq`)**: the set-valued distance-based inexact proximal
   operator `prox_{γ φ}^ε(z) = {y | 0 ≤ ε ∧ ‖y - prox_{γ φ}(z)‖ ≤ √(2 γ ε)}`, its comparison with
   proximal suboptimality (`mem_inexactProx_of_subopt`), and global Hilbert-space convergence theory
   under `∑ √(γ_k ε_k) < ∞` for lower-bounded proper convex lower semicontinuous functionals:
   - Step-difference summability `∑ γ_k⁻¹ ‖y_{k+1} - y_k‖² < ∞` and vanishing
     `γ_k⁻¹ (y_{k+1} - y_k) → 0` (`inexactPPA_summable_sq_div`,
     `inexactPPA_tendsto_scaled_diff_zero`).
   - Minimality of every weak sequential cluster point (hence every strong accumulation point) and
     norm divergence `‖y_k‖ → ∞` in complete Hilbert spaces when no minimizer exists
     (`inexactPPA_isMinOn_of_mem_weakSeqClusterSet`,
     `inexactPPA_tendsto_norm_atTop_of_not_exists_isMinOn`).
   - Weak Hilbert convergence (`inexactPPA_existsUnique_isMinOn_and_tendsto_toWeakSpace`) and strong
     finite-dimensional convergence (`inexactPPA_existsUnique_isMinOn_and_tendsto`) to a minimizer
     whenever one exists.

## Main definitions

- `PaperLib.Optimization.inexactProx`: set-valued `ε`-inexact proximal mapping.
- `PaperLib.Optimization.IsInexactPPASeq`: predicate characterizing inexact PPA sequences.

## Main results

- `PaperLib.Optimization.four_point_norm_sq_add_norm_sq_eq`,
  `PaperLib.Optimization.four_point_norm_sq_le`,
  `PaperLib.Optimization.three_point_proximalMap_le`,
  `PaperLib.Optimization.three_point_proximalMap_toReal_le`,
  `PaperLib.Optimization.tendsto_of_forall_tendsto_norm_sub_of_acc_subset`.
- `PaperLib.Optimization.inexactProx_def`, `PaperLib.Optimization.mem_inexactProx_iff`,
  `PaperLib.Optimization.inexactProx_zero`, `PaperLib.Optimization.proximalMap_mem_inexactProx`,
  `PaperLib.Optimization.inexactProx_mono`, `PaperLib.Optimization.mem_inexactProx_of_subopt`.
- `PaperLib.Optimization.isInexactPPASeq_def`, `PaperLib.Optimization.isInexactPPASeq_iff`,
  `PaperLib.Optimization.inexactPPA_summable_sq_div`,
  `PaperLib.Optimization.inexactPPA_tendsto_scaled_diff_zero`,
  `PaperLib.Optimization.inexactPPA_isMinOn_of_mem_weakSeqClusterSet`,
  `PaperLib.Optimization.inexactPPA_isMinOn_of_subseq_tendsto`,
  `PaperLib.Optimization.inexactPPA_tendsto_norm_atTop_of_not_exists_isMinOn`,
  `PaperLib.Optimization.inexactPPA_existsUnique_isMinOn_and_tendsto_toWeakSpace`,
  `PaperLib.Optimization.inexactPPA_existsUnique_isMinOn_and_tendsto`.

## References

- R. T. Rockafellar, *Monotone Operators and the Proximal Point Algorithm*, SIAM J. Control Optim.
  14 (1976), 877–898, doi:10.1137/0314056.
- M. V. Solodov and B. F. Svaiter, *A Unified Framework for Some Inexact Proximal Point
  Algorithms*, Numer. Funct. Anal. Optim. 22 (2001), 1013–1035, doi:10.1081/nfa-100108320.
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, Cham, 2017, doi:10.1007/978-3-319-48311-5.

## Tags

proximal point algorithm, inexact proximal operator, Banert lemma, Opial lemma, Hilbert space
-/

public section

noncomputable section

open Bornology Filter Set Topology Optimization
open scoped BigOperators NNReal RealInnerProductSpace

namespace PaperLib.Optimization

/-! ### Four-Point Identity, Three-Point Proximal Inequalities, and Banert's Lemma -/

section FourThreePointAndBanert

/-- Exact Hilbert four-point identity:
`‖x - z‖² + ‖x - w‖² + ‖y - z‖² + ‖y - w‖² = ‖x - y‖² + ‖z - w‖² + ‖(x + y) - (z + w)‖²`. -/
theorem four_point_norm_sq_add_norm_sq_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y z w : H) :
    ‖x - z‖ ^ 2 + ‖x - w‖ ^ 2 + ‖y - z‖ ^ 2 + ‖y - w‖ ^ 2 =
      ‖x - y‖ ^ 2 + ‖z - w‖ ^ 2 + ‖(x + y) - (z + w)‖ ^ 2 := by
  rw [norm_sub_sq_real x z, norm_sub_sq_real x w, norm_sub_sq_real y z, norm_sub_sq_real y w,
    norm_sub_sq_real x y, norm_sub_sq_real z w, norm_sub_sq_real (x + y) (z + w),
    norm_add_sq_real x y, norm_add_sq_real z w, inner_add_left, inner_add_right, inner_add_right]
  ring

/-- **Four-point inequality** on any real inner product space:
`‖x - y‖² + ‖z - w‖² ≤ ‖x - z‖² + ‖x - w‖² + ‖y - z‖² + ‖y - w‖²`. -/
theorem four_point_norm_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z w : H) :
    ‖x - y‖ ^ 2 + ‖z - w‖ ^ 2 ≤ ‖x - z‖ ^ 2 + ‖x - w‖ ^ 2 + ‖y - z‖ ^ 2 + ‖y - w‖ ^ 2 := by
  rw [four_point_norm_sq_add_norm_sq_eq]
  linarith [sq_nonneg ‖(x + y) - (z + w)‖]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {φ : H → EReal} {τ : ℝ≥0}

/-- **Three-point proximal inequality (real form):** whenever `φ w ≠ ⊤`,
`(φ (prox_{τ φ} z)).toReal ≤ (φ w).toReal + (2 τ)⁻¹ (‖z - w‖² - ‖z - p‖² - ‖w - p‖²)`. -/
theorem three_point_proximalMap_toReal_le (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hτ : 0 < τ) (z : H) {w : H} (hw : φ w ≠ ⊤) :
    (φ (TauCeti.proximalMap φ τ z)).toReal ≤
      (φ w).toReal + (2 * (τ : ℝ))⁻¹ *
        (‖z - w‖ ^ 2 - ‖z - TauCeti.proximalMap φ τ z‖ ^ 2 -
          ‖w - TauCeti.proximalMap φ τ z‖ ^ 2) := by
  have h1 := TauCeti.moreauEnvelope_add_div_le_toReal_add_div hφ hconv hlsc hτ z hw
  have h2 := TauCeti.moreauEnvelope_eq_toReal_add_div hφ hconv hlsc hτ z
  have heq1 : ‖z - TauCeti.proximalMap φ τ z‖ ^ 2 / (2 * (τ : ℝ)) =
      (2 * (τ : ℝ))⁻¹ * ‖z - TauCeti.proximalMap φ τ z‖ ^ 2 := div_eq_inv_mul _ _
  have heq2 : ‖w - TauCeti.proximalMap φ τ z‖ ^ 2 / (2 * (τ : ℝ)) =
      (2 * (τ : ℝ))⁻¹ * ‖w - TauCeti.proximalMap φ τ z‖ ^ 2 := div_eq_inv_mul _ _
  have heq3 : ‖z - w‖ ^ 2 / (2 * (τ : ℝ)) = (2 * (τ : ℝ))⁻¹ * ‖z - w‖ ^ 2 := div_eq_inv_mul _ _
  linarith

/-- **Three-point proximal inequality (`EReal` form):** for every `w : H`,
`φ (prox_{τ φ} z) ≤ φ w + (2 τ)⁻¹ (‖z - w‖² - ‖z - p‖² - ‖w - p‖²)`. -/
theorem three_point_proximalMap_le (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hτ : 0 < τ) (z w : H) :
    φ (TauCeti.proximalMap φ τ z) ≤ φ w +
      ((((2 * (τ : ℝ))⁻¹ *
        (‖z - w‖ ^ 2 - ‖z - TauCeti.proximalMap φ τ z‖ ^ 2 -
          ‖w - TauCeti.proximalMap φ τ z‖ ^ 2) : ℝ) : EReal)) := by
  rcases eq_or_ne (φ w) ⊤ with hw | hw
  · rw [hw, EReal.top_add_coe]; exact le_top
  · have hp_top := TauCeti.apply_proximalMap_ne_top hφ hconv hlsc hτ z
    have hp_bot := hφ.ne_bot (TauCeti.proximalMap φ τ z)
    have hw_bot := hφ.ne_bot w
    rw [← EReal.coe_toReal hp_top hp_bot, ← EReal.coe_toReal hw hw_bot, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    exact three_point_proximalMap_toReal_le hφ hconv hlsc hτ z hw

/-- **Banert's accumulation-point convergence lemma:** in any proper normed additive commutative
group (in particular any finite-dimensional real normed space), if `Y` is nonempty, every
subsequential accumulation point of `y` lies in `Y`, and `‖y k - z‖` converges for every `z ∈ Y`,
then `y` converges in norm to a unique point `yStar ∈ Y`. -/
theorem tendsto_of_forall_tendsto_norm_sub_of_acc_subset {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {Y : Set E} (hY : Y.Nonempty) {y : ℕ → E}
    (hacc : ∀ yLim : E,
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ y (φ k)) atTop (𝓝 yLim)) → yLim ∈ Y)
    (hlim : ∀ z ∈ Y, ∃ l : ℝ, Tendsto (fun k ↦ ‖y k - z‖) atTop (𝓝 l)) :
    ∃! yStar : E, yStar ∈ Y ∧ Tendsto y atTop (𝓝 yStar) := by
  have hbdd := isBounded_of_forall_tendsto_norm_sub hY hlim
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hcomp : IsCompact (Metric.closedBall (0 : E) R) := isCompact_closedBall (0 : E) R
  obtain ⟨yStar, -, φ, hφ, hlim_φ⟩ := hcomp.tendsto_subseq fun k ↦
    Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hR _ (mem_range_self k))
  have hyStar_mem : yStar ∈ Y := hacc yStar ⟨φ, hφ, hlim_φ⟩
  obtain ⟨l, hl⟩ := hlim yStar hyStar_mem
  have hzero : Tendsto (fun k ↦ ‖y (φ k) - yStar‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hlim_φ
  have hl_zero : l = 0 := tendsto_nhds_unique (hl.comp hφ.tendsto_atTop) hzero
  have hy_tendsto : Tendsto y atTop (𝓝 yStar) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (hl_zero ▸ hl)
  refine ⟨yStar, ⟨hyStar_mem, hy_tendsto⟩, fun z ⟨_, hz⟩ ↦ tendsto_nhds_unique hz hy_tendsto⟩

end FourThreePointAndBanert

/-! ### Inexact Proximal Mapping and Inexact PPA Sequences -/

section InexactProxDefs

variable {H : Type*} [NormedAddCommGroup H]

/-- Set-valued *`ε`-inexact proximal mapping* `prox_{γ φ}^ε(z)`: points `y : H` satisfying
`0 ≤ ε` and `‖y - prox_{γ φ}(z)‖ ≤ √(2 γ ε)`. -/
@[expose]
def inexactProx (φ : H → EReal) (γ : ℝ≥0) (ε : ℝ) (z : H) : Set H :=
  {y : H | 0 ≤ ε ∧ ‖y - TauCeti.proximalMap φ γ z‖ ≤ Real.sqrt (2 * (γ : ℝ) * ε)}

/-- Definitional equality for `PaperLib.Optimization.inexactProx`. -/
theorem inexactProx_def (φ : H → EReal) (γ : ℝ≥0) (ε : ℝ) (z : H) :
    inexactProx φ γ ε z =
      {y : H | 0 ≤ ε ∧ ‖y - TauCeti.proximalMap φ γ z‖ ≤ Real.sqrt (2 * (γ : ℝ) * ε)} :=
  rfl

/-- Membership characterization for `PaperLib.Optimization.inexactProx`. -/
@[simp, grind =]
theorem mem_inexactProx_iff {φ : H → EReal} {γ : ℝ≥0} {ε : ℝ} {z y : H} :
    y ∈ inexactProx φ γ ε z ↔
      0 ≤ ε ∧ ‖y - TauCeti.proximalMap φ γ z‖ ≤ Real.sqrt (2 * (γ : ℝ) * ε) :=
  Iff.rfl

/-- Exact proximal mapping equals `inexactProx φ γ 0 z`. -/
theorem inexactProx_zero (φ : H → EReal) (γ : ℝ≥0) (z : H) :
    inexactProx φ γ 0 z = {TauCeti.proximalMap φ γ z} := by
  ext y
  simp [norm_le_zero_iff, sub_eq_zero]

/-- For `0 ≤ ε`, the exact proximal point lies in `inexactProx φ γ ε z`. -/
theorem proximalMap_mem_inexactProx (φ : H → EReal) (γ : ℝ≥0) {ε : ℝ} (hε : 0 ≤ ε) (z : H) :
    TauCeti.proximalMap φ γ z ∈ inexactProx φ γ ε z := by
  exact ⟨hε, by simp only [sub_self, norm_zero]; exact Real.sqrt_nonneg _⟩

/-- Monotonicity of `inexactProx` in the tolerance parameter `ε`. -/
theorem inexactProx_mono {φ : H → EReal} {γ : ℝ≥0} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (z : H) :
    inexactProx φ γ ε₁ z ⊆ inexactProx φ γ ε₂ z := by
  intro y hy
  refine ⟨hy.1.trans hε, hy.2.trans (Real.sqrt_le_sqrt ?_)⟩
  exact mul_le_mul_of_nonneg_left hε (by positivity)

/-- **Objective-suboptimality implication:** any `y` satisfying the proximal subproblem to
additive accuracy `ε`, `φ y + (2 γ)⁻¹ ‖y - z‖² ≤ e_γ φ(z) + ε`, automatically satisfies
`y ∈ inexactProx φ γ ε z` (and `0 ≤ ε`). -/
theorem mem_inexactProx_of_subopt [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → EReal}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) {γ : ℝ≥0} (hγ : 0 < γ) {ε : ℝ} {z y : H}
    (hsub : φ y + ((‖y - z‖ ^ 2 / (2 * (γ : ℝ)) : ℝ) : EReal) ≤
      ((TauCeti.moreauEnvelope φ γ z + ε : ℝ) : EReal)) :
    y ∈ inexactProx φ γ ε z := by
  have hy_top : φ y ≠ ⊤ := by
    intro htop
    rw [htop, EReal.top_add_coe] at hsub
    exact EReal.coe_ne_top _ (top_le_iff.1 hsub)
  have hreal : (φ y).toReal + ‖y - z‖ ^ 2 / (2 * (γ : ℝ)) ≤
      TauCeti.moreauEnvelope φ γ z + ε := by
    rwa [← EReal.coe_toReal hy_top (hφ.ne_bot y), ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub
  have hstrong := TauCeti.moreauEnvelope_add_div_le_toReal_add_div hφ hconv hlsc hγ z hy_top
  rw [norm_sub_rev z y] at hstrong
  have hγ_pos : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have hdiv_le : ‖y - TauCeti.proximalMap φ γ z‖ ^ 2 / (2 * (γ : ℝ)) ≤ ε := by linarith
  rw [div_le_iff₀ (by positivity)] at hdiv_le
  have hsq_le : ‖y - TauCeti.proximalMap φ γ z‖ ^ 2 ≤ 2 * (γ : ℝ) * ε := by linarith
  have hε0 : 0 ≤ ε := by
    nlinarith [sq_nonneg ‖y - TauCeti.proximalMap φ γ z‖]
  exact ⟨hε0, Real.le_sqrt_of_sq_le hsq_le⟩

/-- Predicate characterizing an *inexact proximal point algorithm (PPA) sequence* `y : ℕ → H`
for `φ` with lower stepsize bound `0 < γMin ≤ γ k` and step tolerances `ε k`:
`y (k + 1) ∈ inexactProx φ (γ k) (ε k) (y k)` for all `k : ℕ`. -/
@[expose]
def IsInexactPPASeq (φ : H → EReal) (γMin : ℝ≥0) (γ : ℕ → ℝ≥0) (ε : ℕ → ℝ) (y : ℕ → H) :
    Prop :=
  0 < γMin ∧ (∀ k, γMin ≤ γ k) ∧ ∀ k, y (k + 1) ∈ inexactProx φ (γ k) (ε k) (y k)

/-- Definitional equality for `PaperLib.Optimization.IsInexactPPASeq`. -/
theorem isInexactPPASeq_def (φ : H → EReal) (γMin : ℝ≥0) (γ : ℕ → ℝ≥0) (ε : ℕ → ℝ) (y : ℕ → H) :
    IsInexactPPASeq φ γMin γ ε y ↔
      0 < γMin ∧ (∀ k, γMin ≤ γ k) ∧ ∀ k, y (k + 1) ∈ inexactProx φ (γ k) (ε k) (y k) :=
  Iff.rfl

/-- Characterization of `PaperLib.Optimization.IsInexactPPASeq`. -/
@[grind =]
theorem isInexactPPASeq_iff {φ : H → EReal} {γMin : ℝ≥0} {γ : ℕ → ℝ≥0} {ε : ℕ → ℝ}
    {y : ℕ → H} :
    IsInexactPPASeq φ γMin γ ε y ↔
      0 < γMin ∧ (∀ k, γMin ≤ γ k) ∧ ∀ k, y (k + 1) ∈ inexactProx φ (γ k) (ε k) (y k) :=
  Iff.rfl

theorem IsInexactPPASeq.pos_gammaMin {φ : H → EReal} {γMin : ℝ≥0} {γ : ℕ → ℝ≥0} {ε : ℕ → ℝ}
    {y : ℕ → H} (h : IsInexactPPASeq φ γMin γ ε y) : 0 < γMin := h.1

theorem IsInexactPPASeq.gammaMin_le {φ : H → EReal} {γMin : ℝ≥0} {γ : ℕ → ℝ≥0} {ε : ℕ → ℝ}
    {y : ℕ → H} (h : IsInexactPPASeq φ γMin γ ε y) (k : ℕ) : γMin ≤ γ k := h.2.1 k

theorem IsInexactPPASeq.pos_step {φ : H → EReal} {γMin : ℝ≥0} {γ : ℕ → ℝ≥0} {ε : ℕ → ℝ}
    {y : ℕ → H} (h : IsInexactPPASeq φ γMin γ ε y) (k : ℕ) : 0 < γ k :=
  lt_of_lt_of_le h.1 (h.2.1 k)

theorem IsInexactPPASeq.step {φ : H → EReal} {γMin : ℝ≥0} {γ : ℕ → ℝ≥0} {ε : ℕ → ℝ}
    {y : ℕ → H} (h : IsInexactPPASeq φ γMin γ ε y) (k : ℕ) :
    y (k + 1) ∈ inexactProx φ (γ k) (ε k) (y k) := h.2.2 k

theorem IsInexactPPASeq.error_nonneg {φ : H → EReal} {γMin : ℝ≥0} {γ : ℕ → ℝ≥0} {ε : ℕ → ℝ}
    {y : ℕ → H} (h : IsInexactPPASeq φ γMin γ ε y) (k : ℕ) : 0 ≤ ε k :=
  (h.2.2 k).1

theorem IsInexactPPASeq.dist_proximalMap_le {φ : H → EReal} {γMin : ℝ≥0} {γ : ℕ → ℝ≥0}
    {ε : ℕ → ℝ} {y : ℕ → H} (h : IsInexactPPASeq φ γMin γ ε y) (k : ℕ) :
    ‖y (k + 1) - TauCeti.proximalMap φ (γ k) (y k)‖ ≤ Real.sqrt (2 * (γ k : ℝ) * ε k) :=
  (h.2.2 k).2

end InexactProxDefs

/-! ### Global Convergence Analysis of Inexact PPA -/

section InexactPPAConvergence

private lemma summable_mul_error_of_summable_sqrt {γ : ℕ → ℝ≥0} {ε : ℕ → ℝ}
    (hε : ∀ k, 0 ≤ ε k) (hsum : Summable fun k ↦ Real.sqrt ((γ k : ℝ) * ε k)) :
    Summable fun k ↦ (γ k : ℝ) * ε k := by
  let u : ℕ → ℝ := fun k ↦ Real.sqrt ((γ k : ℝ) * ε k)
  have hu_nn (k : ℕ) : 0 ≤ u k := Real.sqrt_nonneg _
  have hu_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ k, u k ≤ M := by
    have ht := hsum.tendsto_atTop_zero
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht 1 zero_lt_one
    let M₀ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ u
    refine ⟨max M₀ 1, le_trans zero_le_one (le_max_right _ _), fun k ↦ ?_⟩
    by_cases hk : k ≤ N
    · exact (Finset.le_sup' u (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans
        (le_max_left _ _)
    · have hdist := hN k (Nat.le_of_not_ge hk)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu_nn k)] at hdist
      exact hdist.le.trans (le_max_right _ _)
  obtain ⟨M, -, hM⟩ := hu_bdd
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (γ k).coe_nonneg (hε k)) (fun k ↦ ?_)
    (hsum.mul_left M)
  have hsq : u k ^ 2 = (γ k : ℝ) * ε k :=
    Real.sq_sqrt (mul_nonneg (γ k).coe_nonneg (hε k))
  calc (γ k : ℝ) * ε k = u k * u k := by rw [← hsq, sq]
    _ ≤ M * u k := mul_le_mul_of_nonneg_right (hM k) (hu_nn k)

private lemma summable_error_of_summable_sqrt {γMin : ℝ≥0} (hγMin : 0 < γMin) {γ : ℕ → ℝ≥0}
    (hγ : ∀ k, γMin ≤ γ k) {ε : ℕ → ℝ} (hε : ∀ k, 0 ≤ ε k)
    (hsum : Summable fun k ↦ Real.sqrt ((γ k : ℝ) * ε k)) :
    Summable ε := by
  have hprod := summable_mul_error_of_summable_sqrt hε hsum
  have hγMin_pos : (0 : ℝ) < γMin := NNReal.coe_pos.2 hγMin
  refine Summable.of_nonneg_of_le hε (fun k ↦ ?_) (hprod.mul_left (γMin : ℝ)⁻¹)
  have hle : (γMin : ℝ) * ε k ≤ (γ k : ℝ) * ε k :=
    mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (hγ k)) (hε k)
  calc ε k = (γMin : ℝ)⁻¹ * ((γMin : ℝ) * ε k) := by field_simp [hγMin_pos.ne']
    _ ≤ (γMin : ℝ)⁻¹ * ((γ k : ℝ) * ε k) :=
        mul_le_mul_of_nonneg_left hle (inv_pos.2 hγMin_pos).le

private lemma sq_add_three_le {a b c : ℝ} :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

private lemma bddBelow_of_isProper_of_isMinOn {E : Type*} {φ : E → EReal} (hφ : TauCeti.IsProper φ)
    {xMin : E} (hmin : IsMinOn φ univ xMin) : ∃ c : ℝ, ∀ x : E, (c : EReal) ≤ φ x := by
  obtain ⟨x₀, hx₀⟩ := hφ.exists_ne_top
  have hle : φ xMin ≤ φ x₀ := isMinOn_univ_iff.1 hmin x₀
  have hmin_top : φ xMin ≠ ⊤ := ne_top_of_le_ne_top hx₀ hle
  refine ⟨(φ xMin).toReal, fun x ↦ ?_⟩
  rw [EReal.coe_toReal hmin_top (hφ.ne_bot xMin)]
  exact isMinOn_univ_iff.1 hmin x

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Inexact PPA step-square summability:** for proper convex lsc `φ` bounded below on a
complete Hilbert space `H`, every inexact PPA sequence with `∑ √(γ_k ε_k) < ∞` satisfies
`Summable fun k ↦ (γ k : ℝ)⁻¹ * ‖y (k + 1) - y k‖ ^ 2`. -/
theorem inexactPPA_summable_sq_div {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hbdd : ∃ c : ℝ, ∀ x : H, (c : EReal) ≤ φ x)
    {γMin : ℝ≥0} {γ : ℕ → ℝ≥0} {ε : ℕ → ℝ} {y : ℕ → H}
    (hppa : IsInexactPPASeq φ γMin γ ε y)
    (hsum : Summable fun k ↦ Real.sqrt ((γ k : ℝ) * ε k)) :
    Summable fun k ↦ (γ k : ℝ)⁻¹ * ‖y (k + 1) - y k‖ ^ 2 := by
  obtain ⟨c, hc⟩ := hbdd
  have hγMin_pos : (0 : ℝ) < γMin := NNReal.coe_pos.2 hppa.pos_gammaMin
  have hsum_prod := summable_mul_error_of_summable_sqrt hppa.error_nonneg hsum
  have hsum_eps := summable_error_of_summable_sqrt hppa.pos_gammaMin hppa.gammaMin_le
    hppa.error_nonneg hsum
  let e : ℕ → H := fun k ↦ TauCeti.proximalMap φ (γ k) (y k)
  have he_sq (k : ℕ) : ‖y (k + 1) - e k‖ ^ 2 ≤ 2 * (γ k : ℝ) * ε k := by
    have hd := hppa.dist_proximalMap_le k
    calc ‖y (k + 1) - e k‖ ^ 2
        ≤ Real.sqrt (2 * (γ k : ℝ) * ε k) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hd 2
      _ = 2 * (γ k : ℝ) * ε k :=
          Real.sq_sqrt (mul_nonneg (by positivity) (hppa.error_nonneg k))
  have h3pt (m : ℕ) : (γ (m + 1) : ℝ)⁻¹ * ‖e (m + 1) - e m‖ ^ 2 ≤
      2 * ((φ (e m)).toReal - (φ (e (m + 1))).toReal) +
        2 * (γMin : ℝ)⁻¹ * ((γ m : ℝ) * ε m) := by
    have hγm1_pos : (0 : ℝ) < γ (m + 1) := NNReal.coe_pos.2 (hppa.pos_step (m + 1))
    have hinv_le : (γ (m + 1) : ℝ)⁻¹ ≤ (γMin : ℝ)⁻¹ :=
      inv_anti₀ hγMin_pos (NNReal.coe_le_coe.2 (hppa.gammaMin_le (m + 1)))
    have ht := three_point_proximalMap_toReal_le hφ hconv hlsc (hppa.pos_step (m + 1)) (y (m + 1))
      (TauCeti.apply_proximalMap_ne_top hφ hconv hlsc (hppa.pos_step m) (y m))
    change (φ (e (m + 1))).toReal ≤ (φ (e m)).toReal + (2 * (γ (m + 1) : ℝ))⁻¹ *
      (‖y (m + 1) - e m‖ ^ 2 - ‖y (m + 1) - e (m + 1)‖ ^ 2 - ‖e m - e (m + 1)‖ ^ 2) at ht
    rw [norm_sub_rev (e m) (e (m + 1))] at ht
    have hdrop : (φ (e (m + 1))).toReal ≤ (φ (e m)).toReal + (2 * (γ (m + 1) : ℝ))⁻¹ *
        (‖y (m + 1) - e m‖ ^ 2 - ‖e (m + 1) - e m‖ ^ 2) := by
      nlinarith [sq_nonneg ‖y (m + 1) - e (m + 1)‖,
        inv_pos.2 (by positivity : 0 < 2 * (γ (m + 1) : ℝ))]
    have hmul : (γ (m + 1) : ℝ)⁻¹ * ‖e (m + 1) - e m‖ ^ 2 ≤
        2 * ((φ (e m)).toReal - (φ (e (m + 1))).toReal) +
          (γ (m + 1) : ℝ)⁻¹ * ‖y (m + 1) - e m‖ ^ 2 := by
      have hid : 2 * ((2 * (γ (m + 1) : ℝ))⁻¹ *
          (‖y (m + 1) - e m‖ ^ 2 - ‖e (m + 1) - e m‖ ^ 2)) =
          (γ (m + 1) : ℝ)⁻¹ * ‖y (m + 1) - e m‖ ^ 2 -
            (γ (m + 1) : ℝ)⁻¹ * ‖e (m + 1) - e m‖ ^ 2 := by
        field_simp [hγm1_pos.ne']
      linarith
    have herr : (γ (m + 1) : ℝ)⁻¹ * ‖y (m + 1) - e m‖ ^ 2 ≤
        2 * (γMin : ℝ)⁻¹ * ((γ m : ℝ) * ε m) := by
      calc (γ (m + 1) : ℝ)⁻¹ * ‖y (m + 1) - e m‖ ^ 2
          ≤ (γ (m + 1) : ℝ)⁻¹ * (2 * (γ m : ℝ) * ε m) :=
            mul_le_mul_of_nonneg_left (he_sq m) (inv_pos.2 hγm1_pos).le
        _ ≤ (γMin : ℝ)⁻¹ * (2 * (γ m : ℝ) * ε m) :=
            mul_le_mul_of_nonneg_right hinv_le (by
              have := hppa.error_nonneg m; positivity)
        _ = 2 * (γMin : ℝ)⁻¹ * ((γ m : ℝ) * ε m) := by ring
    linarith
  have hsum_e : Summable fun m ↦ (γ (m + 1) : ℝ)⁻¹ * ‖e (m + 1) - e m‖ ^ 2 := by
    refine summable_of_sum_range_le (c := 2 * ((φ (e 0)).toReal - c) +
        2 * (γMin : ℝ)⁻¹ * (∑' m, (γ m : ℝ) * ε m))
      (fun m ↦ mul_nonneg (inv_nonneg.2 (γ (m + 1)).coe_nonneg) (sq_nonneg _)) fun N ↦ ?_
    have hsum_step : ∑ m ∈ Finset.range N, (γ (m + 1) : ℝ)⁻¹ * ‖e (m + 1) - e m‖ ^ 2 ≤
        (∑ m ∈ Finset.range N, 2 * ((φ (e m)).toReal - (φ (e (m + 1))).toReal)) +
          ∑ m ∈ Finset.range N, 2 * (γMin : ℝ)⁻¹ * ((γ m : ℝ) * ε m) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun m _ ↦ h3pt m
    have htele : ∑ m ∈ Finset.range N, 2 * ((φ (e m)).toReal - (φ (e (m + 1))).toReal) =
        2 * ((φ (e 0)).toReal - (φ (e N)).toReal) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub' (fun m ↦ (φ (e m)).toReal) N]
    have hc_le : c ≤ (φ (e N)).toReal := by
      have hc' := hc (e N)
      rw [← EReal.coe_toReal (TauCeti.apply_proximalMap_ne_top hφ hconv hlsc (hppa.pos_step N) _)
        (hφ.ne_bot _), EReal.coe_le_coe_iff] at hc'
      exact hc'
    have hsum_tail : ∑ m ∈ Finset.range N, 2 * (γMin : ℝ)⁻¹ * ((γ m : ℝ) * ε m) ≤
        2 * (γMin : ℝ)⁻¹ * ∑' m, (γ m : ℝ) * ε m := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (hsum_prod.sum_le_tsum (Finset.range N) fun k _ ↦
          mul_nonneg (γ k).coe_nonneg (hppa.error_nonneg k))
        (by positivity)
    linarith
  have hsum_shift : Summable fun m ↦ (γ (m + 1) : ℝ)⁻¹ * ‖y (m + 2) - y (m + 1)‖ ^ 2 := by
    have hdom : ∀ m : ℕ, (γ (m + 1) : ℝ)⁻¹ * ‖y (m + 2) - y (m + 1)‖ ^ 2 ≤
        6 * ε (m + 1) + 3 * ((γ (m + 1) : ℝ)⁻¹ * ‖e (m + 1) - e m‖ ^ 2) +
          6 * (γMin : ℝ)⁻¹ * ((γ m : ℝ) * ε m) := fun m ↦ by
      have hγm1_pos : (0 : ℝ) < γ (m + 1) := NNReal.coe_pos.2 (hppa.pos_step (m + 1))
      have hinv_le : (γ (m + 1) : ℝ)⁻¹ ≤ (γMin : ℝ)⁻¹ :=
        inv_anti₀ hγMin_pos (NNReal.coe_le_coe.2 (hppa.gammaMin_le (m + 1)))
      have htri : ‖y (m + 2) - y (m + 1)‖ ≤
          ‖y (m + 2) - e (m + 1)‖ + ‖e (m + 1) - e m‖ + ‖e m - y (m + 1)‖ := by
        calc ‖y (m + 2) - y (m + 1)‖
            = ‖(y (m + 2) - e (m + 1)) + ((e (m + 1) - e m) + (e m - y (m + 1)))‖ := by
              congr 1; abel
          _ ≤ ‖y (m + 2) - e (m + 1)‖ + ‖(e (m + 1) - e m) + (e m - y (m + 1))‖ :=
              norm_add_le _ _
          _ ≤ ‖y (m + 2) - e (m + 1)‖ + (‖e (m + 1) - e m‖ + ‖e m - y (m + 1)‖) :=
              add_le_add le_rfl (norm_add_le _ _)
          _ = _ := by ring
      have hsq_tri := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans sq_add_three_le
      rw [norm_sub_rev (e m) (y (m + 1))] at hsq_tri
      have hmul := mul_le_mul_of_nonneg_left hsq_tri (inv_pos.2 hγm1_pos).le
      have hterm1 : (γ (m + 1) : ℝ)⁻¹ * (3 * ‖y (m + 2) - e (m + 1)‖ ^ 2) ≤ 6 * ε (m + 1) := by
        calc (γ (m + 1) : ℝ)⁻¹ * (3 * ‖y (m + 2) - e (m + 1)‖ ^ 2)
            ≤ (γ (m + 1) : ℝ)⁻¹ * (3 * (2 * (γ (m + 1) : ℝ) * ε (m + 1))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (he_sq (m + 1)) (by norm_num))
                (inv_pos.2 hγm1_pos).le
          _ = 6 * ε (m + 1) := by field_simp [hγm1_pos.ne']; ring
      have hterm3 : (γ (m + 1) : ℝ)⁻¹ * (3 * ‖y (m + 1) - e m‖ ^ 2) ≤
          6 * (γMin : ℝ)⁻¹ * ((γ m : ℝ) * ε m) := by
        calc (γ (m + 1) : ℝ)⁻¹ * (3 * ‖y (m + 1) - e m‖ ^ 2)
            ≤ (γ (m + 1) : ℝ)⁻¹ * (3 * (2 * (γ m : ℝ) * ε m)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (he_sq m) (by norm_num))
                (inv_pos.2 hγm1_pos).le
          _ = (γ (m + 1) : ℝ)⁻¹ * (6 * ((γ m : ℝ) * ε m)) := by ring
          _ ≤ (γMin : ℝ)⁻¹ * (6 * ((γ m : ℝ) * ε m)) := by
              refine mul_le_mul_of_nonneg_right hinv_le ?_
              have := hppa.error_nonneg m; positivity
          _ = 6 * (γMin : ℝ)⁻¹ * ((γ m : ℝ) * ε m) := by ring
      linarith
    have hsum_rhs : Summable fun m ↦
        6 * ε (m + 1) + 3 * ((γ (m + 1) : ℝ)⁻¹ * ‖e (m + 1) - e m‖ ^ 2) +
          6 * (γMin : ℝ)⁻¹ * ((γ m : ℝ) * ε m) :=
      (((hsum_eps.comp_injective (add_left_injective 1)).mul_left 6).add
        (hsum_e.mul_left 3)).add (hsum_prod.mul_left (6 * (γMin : ℝ)⁻¹))
    exact Summable.of_nonneg_of_le
      (fun m ↦ mul_nonneg (inv_nonneg.2 (γ (m + 1)).coe_nonneg) (sq_nonneg _)) hdom hsum_rhs
  exact (summable_nat_add_iff 1).1 hsum_shift

/-- **Vanishing of scaled increments:** under the assumptions of `inexactPPA_summable_sq_div`,
`(γ k : ℝ)⁻¹ • (y (k + 1) - y k) → 0` in norm. -/
theorem inexactPPA_tendsto_scaled_diff_zero {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hbdd : ∃ c : ℝ, ∀ x : H, (c : EReal) ≤ φ x)
    {γMin : ℝ≥0} {γ : ℕ → ℝ≥0} {ε : ℕ → ℝ} {y : ℕ → H}
    (hppa : IsInexactPPASeq φ γMin γ ε y)
    (hsum : Summable fun k ↦ Real.sqrt ((γ k : ℝ) * ε k)) :
    Tendsto (fun k ↦ (γ k : ℝ)⁻¹ • (y (k + 1) - y k)) atTop (𝓝 0) := by
  have hsum_sq := inexactPPA_summable_sq_div hφ hconv hlsc hbdd hppa hsum
  have hγMin_pos : (0 : ℝ) < γMin := NNReal.coe_pos.2 hppa.pos_gammaMin
  have hnorm_sq : Tendsto (fun k ↦ ‖(γ k : ℝ)⁻¹ • (y (k + 1) - y k)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa using hsum_sq.tendsto_atTop_zero.const_mul (γMin : ℝ)⁻¹)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (γ k).coe_nonneg), mul_pow, sq, mul_assoc]
    have hinv : (γ k : ℝ)⁻¹ ≤ (γMin : ℝ)⁻¹ :=
      inv_anti₀ hγMin_pos (NNReal.coe_le_coe.2 (hppa.gammaMin_le k))
    exact mul_le_mul_of_nonneg_right hinv
      (mul_nonneg (inv_nonneg.2 (γ k).coe_nonneg) (sq_nonneg _))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- **Optimality of every weak sequential cluster point:** for proper convex lsc bounded-below
`φ` on a complete Hilbert space `H`, every weak sequential cluster point
`xLim ∈ weakSeqClusterSet y` of an inexact PPA sequence with `∑ √(γ_k ε_k) < ∞` is a global
minimizer of `φ`. -/
theorem inexactPPA_isMinOn_of_mem_weakSeqClusterSet {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hbdd : ∃ c : ℝ, ∀ x : H, (c : EReal) ≤ φ x)
    {γMin : ℝ≥0} {γ : ℕ → ℝ≥0} {ε : ℕ → ℝ} {y : ℕ → H}
    (hppa : IsInexactPPASeq φ γMin γ ε y)
    (hsum : Summable fun k ↦ Real.sqrt ((γ k : ℝ) * ε k))
    {xLim : H} (hxLim : xLim ∈ weakSeqClusterSet y) :
    IsMinOn φ univ xLim := by
  have hγMin_pos : (0 : ℝ) < γMin := NNReal.coe_pos.2 hppa.pos_gammaMin
  have hscaled := inexactPPA_tendsto_scaled_diff_zero hφ hconv hlsc hbdd hppa hsum
  rw [← weakSeqClusterSet_shift y 1] at hxLim
  obtain ⟨ψ, hψ, hy_weak⟩ := hxLim
  let e : ℕ → H := fun k ↦ TauCeti.proximalMap φ (γ k) (y k)
  have herr_lim : Tendsto (fun k ↦ e (ψ k) - y (ψ k + 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun k ↦ Real.sqrt 2 * Real.sqrt ((γ (ψ k) : ℝ) * ε (ψ k)))
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
    · rw [norm_sub_rev]
      simpa only [mul_assoc] using (hppa.dist_proximalMap_le (ψ k)).trans_eq
        (by rw [show 2 * (γ (ψ k) : ℝ) * ε (ψ k) = 2 * ((γ (ψ k) : ℝ) * ε (ψ k)) by ring,
          Real.sqrt_mul (by norm_num)])
    · simpa using (hsum.tendsto_atTop_zero.comp hψ.tendsto_atTop).const_mul (Real.sqrt 2)
  have he_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (e (ψ k))) atTop (𝓝 (toWeakSpace ℝ H xLim)) := by
    have hsplit : (fun k ↦ toWeakSpace ℝ H (e (ψ k))) =
        fun k ↦ toWeakSpaceCLM ℝ H (e (ψ k) - y (ψ k + 1)) +
          toWeakSpace ℝ H (y (ψ k + 1)) := by
      ext k; simp [toWeakSpaceCLM_eq_toWeakSpace]
    rw [hsplit]
    simpa only [Function.comp_def, zero_add, map_zero] using
      (((toWeakSpaceCLM ℝ H).continuous.tendsto 0).comp herr_lim).add hy_weak
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp he_weak.isBounded_range_of_toWeakSpace
  let u : ℕ → H := fun k ↦ (γ k : ℝ)⁻¹ • (y k - e k)
  have hu_lim : Tendsto (fun k ↦ u (ψ k)) atTop (𝓝 0) := by
    have hsub : (fun k ↦ u (ψ k)) = fun k ↦
        (γ (ψ k) : ℝ)⁻¹ • (y (ψ k + 1) - e (ψ k)) -
          (γ (ψ k) : ℝ)⁻¹ • (y (ψ k + 1) - y (ψ k)) := by
      ext k; simp only [u, ← smul_sub]; congr 1; abel
    have hterm1 : Tendsto (fun k ↦ (γ (ψ k) : ℝ)⁻¹ • (y (ψ k + 1) - e (ψ k))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun k ↦ (γMin : ℝ)⁻¹ * ‖e (ψ k) - y (ψ k + 1)‖)
        (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (γ (ψ k)).coe_nonneg), norm_sub_rev]
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ hγMin_pos (NNReal.coe_le_coe.2 (hppa.gammaMin_le (ψ k)))) (norm_nonneg _)
      · simpa using
          ((tendsto_zero_iff_norm_tendsto_zero.1 herr_lim).const_mul (γMin : ℝ)⁻¹)
    rw [hsub]
    simpa using hterm1.sub (hscaled.comp hψ.tendsto_atTop)
  have hwlsc := hlsc.isWeakSeqLowerSemicontinuous_of_convex_epigraph hconv
  have hliminf_le := (TauCeti.isWeakSeqLowerSemicontinuous_iff.1 hwlsc) he_weak
  rw [isMinOn_univ_iff]
  intro z
  rcases eq_or_ne (φ z) ⊤ with hz | hz
  · rw [hz]; exact le_top
  have hinner : Tendsto (fun k ↦ ⟪z - e (ψ k), u (ψ k)⟫) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun k ↦ (‖z‖ + R) * ‖u (ψ k)‖)
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
    · rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm (z - e (ψ k)) (u (ψ k))).trans ?_
      have hz_bd : ‖z - e (ψ k)‖ ≤ ‖z‖ + R :=
        (norm_sub_le z _).trans (add_le_add le_rfl (hR _ (mem_range_self k)))
      exact mul_le_mul_of_nonneg_right hz_bd (norm_nonneg _)
    · simpa using
        ((tendsto_zero_iff_norm_tendsto_zero.1 hu_lim).const_mul (‖z‖ + R))
  have hφ_le_coe : ∀ r : ℝ, (φ z).toReal < r → φ xLim ≤ (r : EReal) := fun r hr ↦ by
    have hev : ∀ᶠ k in atTop, φ (e (ψ k)) ≤ (r : EReal) := by
      filter_upwards [Filter.eventually_atTop.2
        (Metric.tendsto_atTop.mp hinner (r - (φ z).toReal) (sub_pos.2 hr))] with k hk
      have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H)
        (TauCeti.smul_sub_proximalMap_mem_subdifferential hφ hconv hlsc (hppa.pos_step (ψ k))
          (y (ψ k))) hz
      change (φ (e (ψ k))).toReal + ⟪z - e (ψ k), u (ψ k)⟫ ≤ (φ z).toReal at hsub
      rw [Real.dist_eq, sub_zero, abs_lt] at hk
      rw [← EReal.coe_toReal
          (TauCeti.apply_proximalMap_ne_top hφ hconv hlsc (hppa.pos_step (ψ k)) (y (ψ k)))
          (hφ.ne_bot _), EReal.coe_le_coe_iff]
      linarith [hk.1]
    refine hliminf_le.trans (Filter.liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_)
    obtain ⟨_, hb', hev'⟩ := (hb.and hev).exists
    exact hb'.trans hev'
  rw [← EReal.coe_toReal hz (hφ.ne_bot z)]
  induction hfx : φ xLim with
  | bot => exact bot_le
  | top =>
    have hcontra := hφ_le_coe ((φ z).toReal + 1) (lt_add_one _)
    rw [hfx] at hcontra
    exact absurd (top_le_iff.1 hcontra) (EReal.coe_ne_top _)
  | coe s =>
    rw [EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    exact EReal.coe_le_coe_iff.1 (hfx ▸ hφ_le_coe ((φ z).toReal + δ) (lt_add_of_pos_right _ hδ))

/-- Strong subsequential accumulation point specialization of
`inexactPPA_isMinOn_of_mem_weakSeqClusterSet`. -/
theorem inexactPPA_isMinOn_of_subseq_tendsto {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hbdd : ∃ c : ℝ, ∀ x : H, (c : EReal) ≤ φ x)
    {γMin : ℝ≥0} {γ : ℕ → ℝ≥0} {ε : ℕ → ℝ} {y : ℕ → H}
    (hppa : IsInexactPPASeq φ γMin γ ε y)
    (hsum : Summable fun k ↦ Real.sqrt ((γ k : ℝ) * ε k))
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {xLim : H}
    (hxLim : Tendsto (fun k ↦ y (σ k)) atTop (𝓝 xLim)) :
    IsMinOn φ univ xLim :=
  inexactPPA_isMinOn_of_mem_weakSeqClusterSet hφ hconv hlsc hbdd hppa hsum
    ⟨σ, hσ, ((toWeakSpaceCLM ℝ H).continuous.tendsto xLim).comp hxLim⟩

private lemma exists_strictMono_norm_le_of_not_tendsto_atTop {E : Type*} [NormedAddCommGroup E]
    {y : ℕ → E} (h : ¬ Tendsto (fun k ↦ ‖y k‖) atTop atTop) :
    ∃ C : ℝ, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k, ‖y (ψ k)‖ ≤ C := by
  rw [tendsto_atTop_atTop] at h
  push Not at h
  obtain ⟨C, hC⟩ := h
  have hstep : ∀ n : ℕ, ∃ k ≥ n, ‖y k‖ ≤ C := fun n ↦
    let ⟨k, hk, hlt⟩ := hC n; ⟨k, hk, hlt.le⟩
  choose f hf_ge hf_le using hstep
  let ψ : ℕ → ℕ := Nat.rec (f 0) fun _ prev ↦ f (prev + 1)
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hf_ge (ψ k + 1))
  refine ⟨C, ψ, hψ_mono, fun k ↦ ?_⟩
  cases k with
  | zero => exact hf_le 0
  | succ k => exact hf_le (ψ k + 1)

/-- **Norm divergence when no minimizer exists:** in any complete real Hilbert space `H`, if
`φ` is proper, convex, lsc, and bounded below, yet attains no global minimum on `H`, then every
inexact PPA sequence with `∑ √(γ_k ε_k) < ∞` satisfies `‖y k‖ → +∞`. -/
theorem inexactPPA_tendsto_norm_atTop_of_not_exists_isMinOn {φ : H → EReal}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) (hbdd : ∃ c : ℝ, ∀ x : H, (c : EReal) ≤ φ x)
    {γMin : ℝ≥0} {γ : ℕ → ℝ≥0} {ε : ℕ → ℝ} {y : ℕ → H}
    (hppa : IsInexactPPASeq φ γMin γ ε y)
    (hsum : Summable fun k ↦ Real.sqrt ((γ k : ℝ) * ε k))
    (hnomin : ¬ ∃ xMin : H, IsMinOn φ univ xMin) :
    Tendsto (fun k ↦ ‖y k‖) atTop atTop := by
  by_contra hnot
  obtain ⟨C, ψ, hψ, hle⟩ := exists_strictMono_norm_le_of_not_tendsto_atTop hnot
  have hbdd_sub : Bornology.IsBounded (range fun k ↦ y (ψ k)) :=
    isBounded_iff_forall_norm_le.2 ⟨C, by rintro _ ⟨k, rfl⟩; exact hle k⟩
  obtain ⟨xLim, σ, hσ, hlim⟩ := weakSeqClusterSet_nonempty_of_isBounded hbdd_sub
  exact hnomin ⟨xLim, inexactPPA_isMinOn_of_mem_weakSeqClusterSet hφ hconv hlsc hbdd hppa hsum
    ⟨fun k ↦ ψ (σ k), hψ.comp hσ, hlim⟩⟩

/-- **Weak Hilbert convergence when a minimizer exists:** if `φ` is proper, convex, and lsc on a
complete Hilbert space `H` and admits at least one global minimizer, then every inexact PPA
sequence with `∑ √(γ_k ε_k) < ∞` converges weakly to a unique global minimizer of `φ`. -/
theorem inexactPPA_existsUnique_isMinOn_and_tendsto_toWeakSpace {φ : H → EReal}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) {γMin : ℝ≥0} {γ : ℕ → ℝ≥0} {ε : ℕ → ℝ} {y : ℕ → H}
    (hppa : IsInexactPPASeq φ γMin γ ε y)
    (hsum : Summable fun k ↦ Real.sqrt ((γ k : ℝ) * ε k))
    (hmin : ∃ xMin : H, IsMinOn φ univ xMin) :
    ∃! xStar : H, IsMinOn φ univ xStar ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨xMin, hxMin⟩ := hmin
  have hbdd := bddBelow_of_isProper_of_isMinOn hφ hxMin
  let Y : Set H := {z : H | IsMinOn φ univ z}
  have hY_ne : Y.Nonempty := ⟨xMin, hxMin⟩
  have hlim : ∀ z ∈ Y, ∃ l : ℝ, Tendsto (fun k ↦ ‖y k - z‖) atTop (𝓝 l) := fun z hz ↦ by
    have hfix (k : ℕ) : TauCeti.proximalMap φ (γ k) z = z :=
      (TauCeti.proximalMap_eq_self_iff_isMinOn hφ hconv hlsc (hppa.pos_step k) z).2 hz
    have hrec (k : ℕ) : ‖y (k + 1) - z‖ ≤ ‖y k - z‖ + Real.sqrt (2 * (γ k : ℝ) * ε k) := by
      have hlip := (TauCeti.lipschitzWith_proximalMap hφ hconv hlsc (hppa.pos_step k)).dist_le_mul
        (y k) z
      simp only [NNReal.coe_one, one_mul, dist_eq_norm, hfix k] at hlip
      have htri : ‖y (k + 1) - z‖ ≤
          ‖y (k + 1) - TauCeti.proximalMap φ (γ k) (y k)‖ +
            ‖TauCeti.proximalMap φ (γ k) (y k) - z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      linarith [hppa.dist_proximalMap_le k]
    have hsum_sqrt2 : Summable fun k ↦ Real.sqrt (2 * (γ k : ℝ) * ε k) := by
      have heq : (fun k ↦ Real.sqrt (2 * (γ k : ℝ) * ε k)) =
          fun k ↦ Real.sqrt 2 * Real.sqrt ((γ k : ℝ) * ε k) := by
        ext k
        rw [show 2 * (γ k : ℝ) * ε k = 2 * ((γ k : ℝ) * ε k) by ring,
          Real.sqrt_mul (by norm_num)]
      rw [heq]
      exact hsum.mul_left (Real.sqrt 2)
    obtain ⟨l, _, hl⟩ :=
      (quasi_fejer_additive (u := fun k ↦ ‖y k - z‖) (b := fun _ ↦ 0)
        (ε := fun k ↦ Real.sqrt (2 * (γ k : ℝ) * ε k)) (fun _ ↦ norm_nonneg _)
        (fun _ ↦ le_rfl) (fun _ ↦ Real.sqrt_nonneg _)
        (fun k ↦ by simpa only [sub_zero] using hrec k) hsum_sqrt2).2.2
    exact ⟨l, hl⟩
  have hsub : weakSeqClusterSet y ⊆ Y := fun _ hz ↦
    inexactPPA_isMinOn_of_mem_weakSeqClusterSet hφ hconv hlsc hbdd hppa hsum hz
  exact existsUnique_mem_and_tendsto_toWeakSpace_of_forall_tendsto_norm_sub hY_ne hlim hsub

/-- **Strong finite-dimensional convergence when a minimizer exists:** in a finite-dimensional
real inner product space `H`, if `φ` is proper, convex, and lsc and attains a global minimum, then
every inexact PPA sequence with `∑ √(γ_k ε_k) < ∞` converges in norm to a unique minimizer of
`φ`. -/
theorem inexactPPA_existsUnique_isMinOn_and_tendsto [FiniteDimensional ℝ H] {φ : H → EReal}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) {γMin : ℝ≥0} {γ : ℕ → ℝ≥0} {ε : ℕ → ℝ} {y : ℕ → H}
    (hppa : IsInexactPPASeq φ γMin γ ε y)
    (hsum : Summable fun k ↦ Real.sqrt ((γ k : ℝ) * ε k))
    (hmin : ∃ xMin : H, IsMinOn φ univ xMin) :
    ∃! xStar : H, IsMinOn φ univ xStar ∧ Tendsto y atTop (𝓝 xStar) := by
  obtain ⟨xStar, ⟨hxStar, hweak⟩, huniq⟩ :=
    inexactPPA_existsUnique_isMinOn_and_tendsto_toWeakSpace hφ hconv hlsc hppa hsum hmin
  refine ⟨xStar, ⟨hxStar, ?_⟩, fun z ⟨hz_min, hz_lim⟩ ↦ ?_⟩
  · obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hweak.isBounded_range_of_toWeakSpace
    have : ProperSpace H := FiniteDimensional.proper ℝ H
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε₀, hε₀, hfreq⟩ := hnot
    have hstep : ∀ n : ℕ, ∃ k ≥ n, ε₀ ≤ dist (y k) xStar := fun n ↦
      let ⟨k, hk, hle⟩ := hfreq n; ⟨k, hk, hle⟩
    choose f hf_ge hf_le using hstep
    let σ : ℕ → ℕ := Nat.rec (f 0) fun _ prev ↦ f (prev + 1)
    have hσ : StrictMono σ := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hf_ge (σ k + 1))
    have hmem : ∀ k, y (σ k) ∈ Metric.closedBall (0 : H) C := fun k ↦
      Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hC _ (mem_range_self _))
    obtain ⟨z, -, τ, hτ, hz_lim⟩ := (isCompact_closedBall (0 : H) C).tendsto_subseq hmem
    have hz_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (y (σ (τ k)))) atTop
        (𝓝 (toWeakSpace ℝ H z)) :=
      ((toWeakSpaceCLM ℝ H).continuous.tendsto z).comp hz_lim
    have hx_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (y (σ (τ k)))) atTop
        (𝓝 (toWeakSpace ℝ H xStar)) :=
      hweak.comp (hσ.comp hτ).tendsto_atTop
    have hzx : z = xStar :=
      (toWeakSpace ℝ H).injective (tendsto_nhds_unique hz_weak hx_weak)
    have hdist_lim : Tendsto (fun k ↦ dist (y (σ (τ k))) xStar) atTop (𝓝 0) :=
      hzx ▸ tendsto_iff_dist_tendsto_zero.1 hz_lim
    have hdist_ge : ∀ k, ε₀ ≤ dist (y (σ (τ k))) xStar := fun k ↦ by
      rcases τ k with _ | m
      · exact hf_le 0
      · exact hf_le (σ m + 1)
    have hcontra : ε₀ ≤ 0 := ge_of_tendsto hdist_lim (Eventually.of_forall hdist_ge)
    linarith
  · exact huniq z ⟨hz_min, ((toWeakSpaceCLM ℝ H).continuous.tendsto z).comp hz_lim⟩

end InexactPPAConvergence

/-! ### Non-vacuity and Divergence Witnesses -/

section Witnesses

/-- Active convergent `[Nontrivial H]` witness: for nonzero `v : H`, `φ x = ‖x - v‖ ^ 2 / 2`
with step size `γ k = 1`, summable proximal errors `ε k = (2⁻¹ : ℝ) * (4⁻¹ : ℝ) ^ k`, and
inexact iterates `y 0 = 0`, `y (k + 1) = prox_φ(y k) + √(2 ε k) • (‖v‖⁻¹ • v)` (strictly
inexact at every step!), satisfying `IsInexactPPASeq` and converging weakly (in fact in norm!)
to the unique minimizer `v ≠ 0`. -/
private theorem exists_inexactPPA_convergent_witness (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (φ : H → EReal) (v : H) (γ : ℕ → ℝ≥0) (ε : ℕ → ℝ) (y : ℕ → H),
      v ≠ 0 ∧ TauCeti.IsProper φ ∧ Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2} ∧
        LowerSemicontinuous φ ∧ IsInexactPPASeq φ 1 γ ε y ∧
        (Summable fun k ↦ Real.sqrt ((γ k : ℝ) * ε k)) ∧
        (∀ k, y (k + 1) ≠ TauCeti.proximalMap φ (γ k) (y k)) ∧
        (∃! xStar : H, IsMinOn φ univ xStar ∧
          Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H xStar))) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let φ : H → EReal := fun x ↦ ((‖x - v‖ ^ 2 / 2 : ℝ) : EReal)
  have hφ : TauCeti.IsProper φ := TauCeti.isProper_coe _
  have hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, EReal.coe_le_coe_iff, φ] at hp₁ hp₂ ⊢
    have hdecomp : a • p₁.1 + b • p₂.1 - v = a • (p₁.1 - v) + b • (p₂.1 - v) := by
      calc a • p₁.1 + b • p₂.1 - v = a • p₁.1 + b • p₂.1 - (a + b) • v := by rw [hab, one_smul]
        _ = a • (p₁.1 - v) + b • (p₂.1 - v) := by rw [add_smul, smul_sub, smul_sub]; abel
    have htri : ‖a • p₁.1 + b • p₂.1 - v‖ ≤ a * ‖p₁.1 - v‖ + b * ‖p₂.1 - v‖ := by
      rw [hdecomp]
      exact (norm_add_le _ _).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hdiff : 0 ≤ a * b * (‖p₁.1 - v‖ - ‖p₂.1 - v‖) ^ 2 := by positivity
    have hid : (a * ‖p₁.1 - v‖ + b * ‖p₂.1 - v‖) ^ 2 =
        (a + b) * (a * ‖p₁.1 - v‖ ^ 2 + b * ‖p₂.1 - v‖ ^ 2) -
          a * b * (‖p₁.1 - v‖ - ‖p₂.1 - v‖) ^ 2 := by ring
    have hquad : (a * ‖p₁.1 - v‖ + b * ‖p₂.1 - v‖) ^ 2 ≤
        a * ‖p₁.1 - v‖ ^ 2 + b * ‖p₂.1 - v‖ ^ 2 := by
      rw [hid, hab, one_mul]
      linarith [hdiff]
    nlinarith
  have hlsc : LowerSemicontinuous φ :=
    (continuous_coe_real_ereal.comp
      (((continuous_id.sub continuous_const).norm.pow 2).div_const 2)).lowerSemicontinuous
  let ε : ℕ → ℝ := fun k ↦ (2⁻¹ : ℝ) * (4⁻¹ : ℝ) ^ k
  have hε0 (k : ℕ) : 0 < ε k := by positivity
  let dir : H := ‖v‖⁻¹ • v
  have hdir_norm : ‖dir‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg v)), inv_mul_cancel₀
      (norm_pos_iff.2 hv).ne']
  let y : ℕ → H := Nat.rec 0 fun k prev ↦
    TauCeti.proximalMap φ 1 prev + Real.sqrt (2 * ε k) • dir
  have hppa : IsInexactPPASeq φ 1 (fun _ ↦ 1) ε y := by
    refine ⟨zero_lt_one, fun _ ↦ le_rfl, fun k ↦ ?_⟩
    refine ⟨(hε0 k).le, ?_⟩
    change ‖(TauCeti.proximalMap φ 1 (y k) + Real.sqrt (2 * ε k) • dir) -
        TauCeti.proximalMap φ 1 (y k)‖ ≤ Real.sqrt (2 * ((1 : ℝ≥0) : ℝ) * ε k)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hdir_norm,
      mul_one, NNReal.coe_one, mul_one]
  have hsum : Summable fun k ↦ Real.sqrt (((1 : ℝ≥0) : ℝ) * ε k) := by
    have heq : (fun k : ℕ ↦ Real.sqrt (((1 : ℝ≥0) : ℝ) * ε k)) =
        fun k ↦ (Real.sqrt 2)⁻¹ * (2⁻¹ : ℝ) ^ k := by
      ext k
      simp only [NNReal.coe_one, one_mul, ε]
      rw [Real.sqrt_mul (by norm_num),
        show (4⁻¹ : ℝ) = (2⁻¹ : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 k, pow_mul,
        Real.sqrt_sq (by positivity), ← Real.sqrt_inv]
    rw [heq]
    exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  have hne (k : ℕ) : y (k + 1) ≠ TauCeti.proximalMap φ 1 (y k) := by
    change TauCeti.proximalMap φ 1 (y k) + Real.sqrt (2 * ε k) • dir ≠
      TauCeti.proximalMap φ 1 (y k)
    intro h
    have hsm : Real.sqrt (2 * ε k) • dir = 0 := by
      simpa using sub_eq_zero.2 h
    have hdir0 : dir = 0 := (smul_eq_zero.1 hsm).resolve_left (Real.sqrt_pos.2 (by positivity)).ne'
    have h10 : (1 : ℝ) = 0 := by simpa [hdir_norm] using congrArg norm hdir0
    norm_num at h10
  have hmin : ∃ xMin : H, IsMinOn φ univ xMin :=
    ⟨v, isMinOn_univ_iff.2 fun z ↦ by
      simp only [φ, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, EReal.coe_zero, EReal.coe_nonneg]
      positivity⟩
  exact ⟨φ, v, fun _ ↦ 1, ε, y, hv, hφ, hconv, hlsc, hppa, hsum, hne,
    inexactPPA_existsUnique_isMinOn_and_tendsto_toWeakSpace hφ hconv hlsc hppa hsum hmin⟩

/-- Active divergent `[Nontrivial H]` witness: for unit `a : H` (`‖a‖ = 1`),
`φ x = (Real.exp ⟪a, x⟫ : EReal)` is proper, convex, lsc, and bounded below (`0 ≤ φ`), attains no
global minimum on `H`, and its exact unit-step PPA sequence satisfies both
`y (k + 1) - y k → 0` and `‖y k‖ → +∞`. -/
private theorem exists_inexactPPA_divergent_witness (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (φ : H → EReal) (γ : ℕ → ℝ≥0) (ε : ℕ → ℝ) (y : ℕ → H),
      TauCeti.IsProper φ ∧ Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2} ∧ LowerSemicontinuous φ ∧
        (∃ c : ℝ, ∀ x : H, (c : EReal) ≤ φ x) ∧ IsInexactPPASeq φ 1 γ ε y ∧
        (Summable fun k ↦ Real.sqrt ((γ k : ℝ) * ε k)) ∧
        (¬ ∃ xMin : H, IsMinOn φ univ xMin) ∧
        Tendsto (fun k ↦ (γ k : ℝ)⁻¹ • (y (k + 1) - y k)) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ ‖y k‖) atTop atTop := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let a : H := ‖v‖⁻¹ • v
  have ha_norm : ‖a‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg v)), inv_mul_cancel₀
      (norm_pos_iff.2 hv).ne']
  let φ : H → EReal := fun x ↦ (Real.exp ⟪a, x⟫ : EReal)
  have hφ : TauCeti.IsProper φ := TauCeti.isProper_coe _
  have hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2} := by
    intro p₁ hp₁ p₂ hp₂ t₁ t₂ ht₁ ht₂ ht12
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, EReal.coe_le_coe_iff, φ] at hp₁ hp₂ ⊢
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hexp := convexOn_exp.2 (mem_univ ⟪a, p₁.1⟫) (mem_univ ⟪a, p₂.1⟫) ht₁ ht₂ ht12
    simp only [smul_eq_mul] at hexp
    exact hexp.trans (add_le_add (mul_le_mul_of_nonneg_left hp₁ ht₁)
      (mul_le_mul_of_nonneg_left hp₂ ht₂))
  have hlsc : LowerSemicontinuous φ :=
    (continuous_coe_real_ereal.comp
      (Real.continuous_exp.comp (continuous_const.inner continuous_id))).lowerSemicontinuous
  have hbdd : ∃ c : ℝ, ∀ x : H, (c : EReal) ≤ φ x :=
    ⟨0, fun x ↦ EReal.coe_nonneg.2 (Real.exp_pos _).le⟩
  let y : ℕ → H := Nat.rec 0 fun _ prev ↦ TauCeti.proximalMap φ 1 prev
  have hppa : IsInexactPPASeq φ 1 (fun _ ↦ 1) (fun _ ↦ 0) y := by
    refine ⟨zero_lt_one, fun _ ↦ le_rfl, fun k ↦ ?_⟩
    change TauCeti.proximalMap φ 1 (y k) ∈ inexactProx φ 1 0 (y k)
    exact proximalMap_mem_inexactProx φ 1 le_rfl (y k)
  have hsum : Summable fun _ : ℕ ↦ Real.sqrt (((1 : ℝ≥0) : ℝ) * 0) := by
    simp only [mul_zero, Real.sqrt_zero]
    exact summable_zero
  have hnomin : ¬ ∃ xMin : H, IsMinOn φ univ xMin := by
    rintro ⟨xMin, hxMin⟩
    have hle := isMinOn_univ_iff.1 hxMin (xMin - a)
    simp only [φ, EReal.coe_le_coe_iff, Real.exp_le_exp, inner_sub_right,
      real_inner_self_eq_norm_sq, ha_norm, one_pow] at hle
    linarith
  exact ⟨φ, fun _ ↦ 1, fun _ ↦ 0, y, hφ, hconv, hlsc, hbdd, hppa, hsum, hnomin,
    inexactPPA_tendsto_scaled_diff_zero hφ hconv hlsc hbdd hppa hsum,
    inexactPPA_tendsto_norm_atTop_of_not_exists_isMinOn hφ hconv hlsc hbdd hppa hsum hnomin⟩

end Witnesses

end PaperLib.Optimization

end
