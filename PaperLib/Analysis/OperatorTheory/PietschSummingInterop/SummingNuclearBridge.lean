/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachIdeal.PNuclear
public import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.ENNReal.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.MetricSpace.Basic
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Lp.Weak
import TauCeti.Analysis.OperatorIdeal.Carrier

/-!
# Bridge Between Absolutely $p$-Summing Operators and $p$-Nuclear Banach Operator Ideals

This module bridges the `TauCeti` extended $p$-summing operator gauge (`summingENorm`,
`TauCeti.absolutelySummingOperators`, `TauCeti.AbsolutelySumming`) and the `PaperLib`
Pietsch Banach operator-ideal framework (`ContinuousLinearMap.OperatorIdeal`,
`NormedOperatorIdeal`, `BanachOperatorIdeal`, and `pNuclearIdeal` / `pNuclearBanachIdeal`).

## Main declarations

* `Analysis.PietschSummingInterop.diagInftyToLp_summingENorm_eq_lpNorm`: exact $p$-summing
  gauge identity `(lp.diagInftyToLp p lam).summingENorm p = ‖lam‖ₑ` for all $1 \le p \le \infty$
  and arbitrary index types `ι`, together with real-valued norm, `TauCeti.summingGauge`,
  `TauCeti.AbsolutelySumming`, and (for `ι = ℕ`) $p$-nuclear norm identities.
* `Analysis.PietschSummingInterop.summingENorm_le_pNuclearNorm` and
  `Analysis.PietschSummingInterop.isPNuclear_implies_absolutelySumming`: every $p$-nuclear
  operator is absolutely $p$-summing with $\pi_p(T) \le \nu_p(T)$, plus exponent monotonicity
  to $q \ge p$ (including $q = \infty$).
* `Analysis.PietschSummingInterop.absolutelySummingOperatorIdeal`,
  `Analysis.PietschSummingInterop.absolutelySummingNormedIdeal`,
  `Analysis.PietschSummingInterop.absolutelySummingBanachIdeal`,
  `Analysis.PietschSummingInterop.absolutelySumming_twoSided_operatorIdeal`,
  `Analysis.PietschSummingInterop.pNuclearToAbsolutelySummingCLM`, and
  `Analysis.PietschSummingInterop.absolutelySummingBanachIdealCarrierEquiv`: packaging
  $\Pi_p$ as a Pietsch Banach operator ideal, two-sided ideal bounds, contractive Banach-ideal
  inclusion $\mathcal{N}_p \hookrightarrow \Pi_p$ compatible with `postcomp`, `precomp`, and
  `inclusion`, and the linear isometric equivalence between the `BanachOperatorIdeal` carrier and
  `TauCeti.AbsolutelySumming`.
* Concrete sharpness and separation witnesses: rank-one equality, `ℂ`, single-coordinate and
  geometric-sequence diagonal `ℓ^∞ → ℓ^p` witnesses, and non-membership of
  `ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2)` in `TauCeti.absolutelySummingOperators` for
  every $1 \le p < \infty$.

## References

* A. Pietsch, *Operator Ideals*, North-Holland, 1980.
* J. Diestel, H. Jarchow, and A. Tonge, *Absolutely Summing Operators*, Cambridge University
  Press, 1995, §§2, 5.
-/

public section

noncomputable section

open Filter Metric Set TauCeti
open scoped ENNReal NNReal Topology

universe u

namespace Analysis.PietschSummingInterop

/-! ### 1. Exact $p$-summing and $p$-nuclear norms of diagonal maps `ℓ^∞ → ℓ^p` -/

section DiagonalSumming

private lemma finset_sum_tsum_eq {α ι : Type*} [Fintype ι] (f : ι → α → ℝ)
    (hf : ∀ k : ι, Summable (f k)) :
    (∑ k : ι, ∑' i : α, f k i) = ∑' i : α, ∑ k : ι, f k i := by
  classical
  have haux : ∀ s : Finset ι,
      (∑ k ∈ s, ∑' i : α, f k i) = ∑' i : α, ∑ k ∈ s, f k i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, ih]
      have hs : Summable (fun i : α ↦ ∑ k ∈ s, f k i) :=
        summable_sum fun k _ ↦ hf k
      rw [← (hf a).tsum_add hs]
      refine tsum_congr fun i ↦ ?_
      rw [Finset.sum_insert ha]
  exact haux Finset.univ

private lemma norm_evalCLM_lp_infty_le_one {ι : Type*} (i : ι) :
    ‖(lp.evalCLM ℂ (fun _ : ι ↦ ℂ) ∞ i : StrongDual ℂ (lp (fun _ : ι ↦ ℂ) ∞))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  simpa only [lp.evalCLM_apply, one_mul] using
    lp.norm_apply_le_norm ENNReal.top_ne_zero x i

private lemma norm_toLp_rpow_eq_sum {E : Type*} [SeminormedAddCommGroup E] {p : ℝ≥0∞}
    (hp0 : 0 < p.toReal) {n : ℕ} (y : Fin n → E) :
    ‖WithLp.toLp p y‖ ^ p.toReal = ∑ k : Fin n, ‖y k‖ ^ p.toReal := by
  rw [PiLp.norm_eq_sum hp0, one_div]
  exact Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    hp0.ne'

/-- The extended $p$-summing gauge of the diagonal map
`lp.diagInftyToLp p lam : ℓ^∞(ι, ℂ) →L[ℂ] ℓ^p(ι, ℂ)` equals `‖lam‖ₑ` for every
`1 ≤ p ≤ ∞`. -/
theorem diagInftyToLp_summingENorm_eq_lpNorm {ι : Type*} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (lam : lp (fun _ : ι ↦ ℂ) p) :
    (lp.diagInftyToLp p lam).summingENorm p = ‖lam‖ₑ := by
  refine le_antisymm ?_ ?_
  · by_cases hp : p = ∞
    · subst hp
      rw [ContinuousLinearMap.summingENorm_top, ← ofReal_norm, lp.norm_diagInftyToLp_eq,
        ofReal_norm]
    · rw [← ofReal_norm, ContinuousLinearMap.summingENorm_le_ofReal_iff (norm_nonneg lam)]
      intro n x
      have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
      rw [← Real.rpow_le_rpow_iff (norm_nonneg _)
        (mul_nonneg (norm_nonneg lam) (apply_nonneg _ _)) hp0]
      rw [norm_toLp_rpow_eq_sum hp0]
      have hterm (k : Fin n) :
          ‖lp.diagInftyToLp p lam (x k)‖ ^ p.toReal =
            ∑' i : ι, ‖lam i‖ ^ p.toReal * ‖x k i‖ ^ p.toReal := by
        rw [lp.norm_rpow_eq_tsum hp0]
        refine tsum_congr fun i ↦ ?_
        rw [lp.diagInftyToLp_apply, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      have hsum_k (k : Fin n) :
          Summable (fun i : ι ↦ ‖lam i‖ ^ p.toReal * ‖x k i‖ ^ p.toReal) := by
        have hdiag := (lp.memℓp (lp.diagInftyToLp p lam (x k))).summable hp0
        refine hdiag.congr fun i ↦ ?_
        rw [lp.diagInftyToLp_apply, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      simp_rw [hterm]
      rw [finset_sum_tsum_eq _ hsum_k]
      have heval (i : ι) :
          (∑ k : Fin n, ‖x k i‖ ^ p.toReal) ≤ (weakLpNorm (𝕜 := ℂ) p x) ^ p.toReal := by
        let ev : StrongDual ℂ (lp (fun _ : ι ↦ ℂ) ∞) :=
          lp.evalCLM ℂ (fun _ : ι ↦ ℂ) ∞ i
        have h1 : (∑ k : Fin n, ‖ev (x k)‖ ^ p.toReal) ≤
            (weakLpNorm (𝕜 := ℂ) p x * ‖ev‖) ^ p.toReal :=
          TauCeti.sum_norm_eval_rpow_le_weakLpNorm p hp x ev
        have h2 : weakLpNorm (𝕜 := ℂ) p x * ‖ev‖ ≤ weakLpNorm (𝕜 := ℂ) p x :=
          mul_le_of_le_one_right (apply_nonneg _ _) (norm_evalCLM_lp_infty_le_one i)
        have h3 : (weakLpNorm (𝕜 := ℂ) p x * ‖ev‖) ^ p.toReal ≤
            (weakLpNorm (𝕜 := ℂ) p x) ^ p.toReal :=
          Real.rpow_le_rpow (mul_nonneg (apply_nonneg _ _) (norm_nonneg _)) h2 hp0.le
        refine le_trans ?_ (h1.trans h3)
        exact le_of_eq (Finset.sum_congr rfl fun k _ ↦ by simp [ev])
      have hpoint (i : ι) :
          (∑ k : Fin n, ‖lam i‖ ^ p.toReal * ‖x k i‖ ^ p.toReal) ≤
            ‖lam i‖ ^ p.toReal * (weakLpNorm (𝕜 := ℂ) p x) ^ p.toReal := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (heval i) (Real.rpow_nonneg (norm_nonneg _) _)
      have hs_lhs :
          Summable (fun i : ι ↦ ∑ k : Fin n, ‖lam i‖ ^ p.toReal * ‖x k i‖ ^ p.toReal) :=
        summable_sum fun k _ ↦ hsum_k k
      have hs_rhs :
          Summable (fun i : ι ↦ ‖lam i‖ ^ p.toReal * (weakLpNorm (𝕜 := ℂ) p x) ^ p.toReal) :=
        ((lp.memℓp lam).summable hp0).mul_right _
      calc
        (∑' i : ι, ∑ k : Fin n, ‖lam i‖ ^ p.toReal * ‖x k i‖ ^ p.toReal)
            ≤ ∑' i : ι, ‖lam i‖ ^ p.toReal * (weakLpNorm (𝕜 := ℂ) p x) ^ p.toReal :=
          hs_lhs.tsum_le_tsum hpoint hs_rhs
        _ = (∑' i : ι, ‖lam i‖ ^ p.toReal) * (weakLpNorm (𝕜 := ℂ) p x) ^ p.toReal :=
          tsum_mul_right
        _ = ‖lam‖ ^ p.toReal * (weakLpNorm (𝕜 := ℂ) p x) ^ p.toReal := by
          rw [lp.norm_rpow_eq_tsum hp0]
        _ = (‖lam‖ * weakLpNorm (𝕜 := ℂ) p x) ^ p.toReal := by
          rw [Real.mul_rpow (norm_nonneg _) (apply_nonneg _ _)]
  · calc
      ‖lam‖ₑ = ENNReal.ofReal ‖lam‖ := (ofReal_norm lam).symm
      _ = ENNReal.ofReal ‖lp.diagInftyToLp p lam‖ := by rw [lp.norm_diagInftyToLp_eq]
      _ = ‖lp.diagInftyToLp p lam‖ₑ := ofReal_norm _
      _ ≤ (lp.diagInftyToLp p lam).summingENorm p :=
        ContinuousLinearMap.enorm_le_summingENorm _

/-- The $p$-summing gauge of `lp.diagInftyToLp p lam` is finite. -/
theorem diagInftyToLp_summingENorm_ne_top {ι : Type*} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (lam : lp (fun _ : ι ↦ ℂ) p) :
    (lp.diagInftyToLp p lam).summingENorm p ≠ ∞ := by
  rw [diagInftyToLp_summingENorm_eq_lpNorm]
  exact eNorm_ne_top

/-- Every diagonal operator `lp.diagInftyToLp p lam : ℓ^∞(ι, ℂ) →L[ℂ] ℓ^p(ι, ℂ)` is
absolutely $p$-summing. -/
theorem diagInftyToLp_mem_absolutelySumming {ι : Type*} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (lam : lp (fun _ : ι ↦ ℂ) p) :
    lp.diagInftyToLp p lam ∈
      TauCeti.absolutelySummingOperators ℂ p (lp (fun _ : ι ↦ ℂ) ∞) (lp (fun _ : ι ↦ ℂ) p) := by
  rw [TauCeti.mem_absolutelySummingOperators, diagInftyToLp_summingENorm_eq_lpNorm]
  exact eNorm_lt_top

/-- The `TauCeti.summingGauge` of `lp.diagInftyToLp p lam` equals `‖lam‖ₑ`. -/
theorem diagInftyToLp_summingGauge_eq_lpNorm {ι : Type*} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (lam : lp (fun _ : ι ↦ ℂ) p) :
    TauCeti.summingGauge ℂ p (lp (fun _ : ι ↦ ℂ) ∞) (lp (fun _ : ι ↦ ℂ) p)
        (lp.diagInftyToLp p lam) = ‖lam‖ₑ := by
  rw [TauCeti.summingGauge_apply, diagInftyToLp_summingENorm_eq_lpNorm]

/-- The real-valued $p$-summing norm of `lp.diagInftyToLp p lam` equals `‖lam‖`. -/
@[simp]
theorem diagInftyToLp_summingNorm_eq_lpNorm {ι : Type*} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (lam : lp (fun _ : ι ↦ ℂ) p) :
    ((lp.diagInftyToLp p lam).summingENorm p).toReal = ‖lam‖ := by
  rw [diagInftyToLp_summingENorm_eq_lpNorm, toReal_eNorm]

/-- The diagonal map `lp.diagInftyToLp p lam` packaged in `TauCeti.AbsolutelySumming`. -/
def diagInftyToLpAS {ι : Type*} (p : ℝ≥0∞) [Fact (1 ≤ p)] (lam : lp (fun _ : ι ↦ ℂ) p) :
    TauCeti.AbsolutelySumming ℂ p (lp (fun _ : ι ↦ ℂ) ∞) (lp (fun _ : ι ↦ ℂ) p) :=
  TauCeti.AbsolutelySumming.mk' (diagInftyToLp_mem_absolutelySumming p lam)

@[simp]
theorem toContinuousLinearMap_diagInftyToLpAS {ι : Type*} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (lam : lp (fun _ : ι ↦ ℂ) p) :
    (diagInftyToLpAS p lam).toContinuousLinearMap = lp.diagInftyToLp p lam := by
  rw [diagInftyToLpAS, TauCeti.AbsolutelySumming.toContinuousLinearMap_mk']

@[simp]
theorem norm_diagInftyToLpAS {ι : Type*} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (lam : lp (fun _ : ι ↦ ℂ) p) :
    ‖diagInftyToLpAS p lam‖ = ‖lam‖ := by
  rw [TauCeti.AbsolutelySumming.norm_def, toContinuousLinearMap_diagInftyToLpAS,
    diagInftyToLp_summingNorm_eq_lpNorm]

/-- Every diagonal operator `lp.diagInftyToLp p lam` on `ℕ` is $p$-nuclear. -/
theorem diagInftyToLp_isPNuclearOperator (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (lam : lp (fun _ : ℕ ↦ ℂ) p) :
    (lp.diagInftyToLp p lam).IsPNuclearOperator p :=
  ⟨lam, ContinuousLinearMap.id ℂ _, ContinuousLinearMap.id ℂ _, by ext x; simp⟩

/-- The $p$-nuclear norm of `lp.diagInftyToLp p lam` on `ℕ` equals `‖lam‖`. -/
@[simp]
theorem diagInftyToLp_pNuclearNorm_eq_lpNorm (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (lam : lp (fun _ : ℕ ↦ ℂ) p) :
    (lp.diagInftyToLp p lam).pNuclearNorm p = ‖lam‖ := by
  refine le_antisymm ?_ ?_
  · have hfac : lp.diagInftyToLp p lam =
        (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) p)).comp
          ((lp.diagInftyToLp p lam).comp
            (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) ∞))) := by
      ext x; simp
    have hle := ContinuousLinearMap.pNuclearNorm_le_of_eq lam
      (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) p))
      (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) ∞)) hfac
    calc
      (lp.diagInftyToLp p lam).pNuclearNorm p
          ≤ ‖ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) p)‖ * ‖lam‖ *
              ‖ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) ∞)‖ := hle
      _ ≤ 1 * ‖lam‖ * 1 := by
        gcongr
        · exact ContinuousLinearMap.norm_id_le
        · exact ContinuousLinearMap.norm_id_le
      _ = ‖lam‖ := by ring
  · rw [← lp.norm_diagInftyToLp_eq lam]
    exact ContinuousLinearMap.norm_le_pNuclearNorm (diagInftyToLp_isPNuclearOperator p lam)

/-- On `lp.diagInftyToLp p lam` over `ℕ`, the $p$-summing norm and $p$-nuclear norm coincide. -/
theorem diagInftyToLp_summingNorm_eq_pNuclearNorm (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (lam : lp (fun _ : ℕ ↦ ℂ) p) :
    ((lp.diagInftyToLp p lam).summingENorm p).toReal =
      (lp.diagInftyToLp p lam).pNuclearNorm p := by
  rw [diagInftyToLp_summingNorm_eq_lpNorm, diagInftyToLp_pNuclearNorm_eq_lpNorm]

end DiagonalSumming

/-! ### 2. $p$-Nuclear operators are absolutely $p$-summing with $\pi_p \le \nu_p$ -/

section PNuclearToSumming

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private lemma summingENorm_le_of_pNuclearFactorization {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {T : E →L[ℂ] F} (lam : lp (fun _ : ℕ ↦ ℂ) p)
    (A : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] F)
    (B : E →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ∞)
    (hfac : T = A.comp ((lp.diagInftyToLp p lam).comp B)) :
    T.summingENorm p ≤ ENNReal.ofReal (‖A‖ * ‖lp.diagInftyToLp p lam‖ * ‖B‖) := by
  rw [hfac]
  calc
    (A.comp ((lp.diagInftyToLp p lam).comp B)).summingENorm p
        = (A ∘L (lp.diagInftyToLp p lam) ∘L B).summingENorm p := rfl
    _ ≤ ‖A‖ₑ * (lp.diagInftyToLp p lam).summingENorm p * ‖B‖ₑ :=
      ContinuousLinearMap.summingENorm_comp_comp_le A (lp.diagInftyToLp p lam) B
    _ = ‖A‖ₑ * ‖lam‖ₑ * ‖B‖ₑ := by rw [diagInftyToLp_summingENorm_eq_lpNorm]
    _ = ENNReal.ofReal ‖A‖ * ENNReal.ofReal ‖lp.diagInftyToLp p lam‖ * ENNReal.ofReal ‖B‖ := by
      rw [ofReal_norm, lp.norm_diagInftyToLp_eq, ofReal_norm, ofReal_norm]
    _ = ENNReal.ofReal (‖A‖ * ‖lp.diagInftyToLp p lam‖ * ‖B‖) := by
      rw [← ENNReal.ofReal_mul (norm_nonneg A),
        ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg A) (norm_nonneg _))]

/-- For every $p$-nuclear operator $T$, the extended $p$-summing gauge is bounded above by the
$p$-nuclear norm: $\pi_p(T) \le \nu_p(T)$. -/
theorem summingENorm_le_pNuclearNorm {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : E →L[ℂ] F}
    (hT : T.IsPNuclearOperator p) :
    T.summingENorm p ≤ ENNReal.ofReal (T.pNuclearNorm p) := by
  rw [ContinuousLinearMap.summingENorm_le_ofReal_iff (ContinuousLinearMap.pNuclearNorm_nonneg p T)]
  intro n x
  by_cases hw : weakLpNorm (𝕜 := ℂ) p x = 0
  · obtain ⟨lam₀, A₀, B₀, h₀⟩ := hT
    have hbound := (ContinuousLinearMap.summingENorm_le_ofReal_iff
      (by positivity : 0 ≤ ‖A₀‖ * ‖lp.diagInftyToLp p lam₀‖ * ‖B₀‖)).1
      (summingENorm_le_of_pNuclearFactorization lam₀ A₀ B₀ h₀) n x
    rw [hw, mul_zero] at hbound ⊢
    exact hbound
  · have hwpos : 0 < weakLpNorm (𝕜 := ℂ) p x :=
      lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm hw)
    rw [← div_le_iff₀ hwpos, ContinuousLinearMap.pNuclearNorm_def]
    obtain ⟨lam₀, A₀, B₀, h₀⟩ := hT
    refine le_csInf ⟨_, lam₀, A₀, B₀, h₀, rfl⟩ ?_
    rintro r ⟨lam, A, B, hfac, rfl⟩
    rw [div_le_iff₀ hwpos]
    exact (ContinuousLinearMap.summingENorm_le_ofReal_iff
      (by positivity : 0 ≤ ‖A‖ * ‖lp.diagInftyToLp p lam‖ * ‖B‖)).1
      (summingENorm_le_of_pNuclearFactorization lam A B hfac) n x

/-- Real-valued form of `summingENorm_le_pNuclearNorm`:
`(T.summingENorm p).toReal ≤ T.pNuclearNorm p`. -/
theorem summingNorm_le_pNuclearNorm {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : E →L[ℂ] F}
    (hT : T.IsPNuclearOperator p) :
    (T.summingENorm p).toReal ≤ T.pNuclearNorm p := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (summingENorm_le_pNuclearNorm hT)
  rwa [ENNReal.toReal_ofReal (ContinuousLinearMap.pNuclearNorm_nonneg p T)] at h

/-- Gauge form of `summingENorm_le_pNuclearNorm`. -/
theorem summingGauge_le_pNuclearNorm {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : E →L[ℂ] F}
    (hT : T.IsPNuclearOperator p) :
    TauCeti.summingGauge ℂ p E F T ≤ ENNReal.ofReal (T.pNuclearNorm p) := by
  rw [TauCeti.summingGauge_apply]
  exact summingENorm_le_pNuclearNorm hT

/-- Every $p$-nuclear operator has finite $p$-summing gauge (`< ∞`). -/
theorem summingENorm_lt_top_of_isPNuclear {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : E →L[ℂ] F}
    (hT : T.IsPNuclearOperator p) :
    T.summingENorm p < ∞ :=
  (summingENorm_le_pNuclearNorm hT).trans_lt ENNReal.ofReal_lt_top

/-- Every $p$-nuclear operator has `T.summingENorm p ≠ ∞`. -/
theorem summingENorm_ne_top_of_isPNuclear {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : E →L[ℂ] F}
    (hT : T.IsPNuclearOperator p) :
    T.summingENorm p ≠ ∞ :=
  (summingENorm_lt_top_of_isPNuclear hT).ne

/-- Every $p$-nuclear operator is absolutely $p$-summing. -/
theorem isPNuclear_implies_absolutelySumming {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : E →L[ℂ] F}
    (hT : T.IsPNuclearOperator p) :
    T ∈ TauCeti.absolutelySummingOperators ℂ p E F :=
  TauCeti.mem_absolutelySummingOperators.2 (summingENorm_lt_top_of_isPNuclear hT)

/-- Exponent monotonicity bridge: every $p$-nuclear operator is absolutely $q$-summing for all
`p ≤ q ≤ ∞`. -/
theorem isPNuclear_implies_absolutelySumming_of_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) {T : E →L[ℂ] F} (hT : T.IsPNuclearOperator p) :
    T ∈ TauCeti.absolutelySummingOperators ℂ q E F :=
  TauCeti.absolutelySummingOperators_le_of_exponent_le hpq
    (isPNuclear_implies_absolutelySumming hT)

/-- Exponent monotonicity norm bound: for $p \le q \le \infty$ and $T \in \mathcal{N}_p(E, F)$,
$\pi_q(T) \le \nu_p(T)$. -/
theorem summingENorm_le_pNuclearNorm_of_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) {T : E →L[ℂ] F} (hT : T.IsPNuclearOperator p) :
    T.summingENorm q ≤ ENNReal.ofReal (T.pNuclearNorm p) :=
  (ContinuousLinearMap.summingENorm_le_summingENorm_of_exponent_le hpq T).trans
    (summingENorm_le_pNuclearNorm hT)

/-- Real-valued exponent monotonicity norm bound: `(T.summingENorm q).toReal ≤ T.pNuclearNorm p`
whenever `p ≤ q` and `T.IsPNuclearOperator p`. -/
theorem summingNorm_le_pNuclearNorm_of_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) {T : E →L[ℂ] F} (hT : T.IsPNuclearOperator p) :
    (T.summingENorm q).toReal ≤ T.pNuclearNorm p := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (summingENorm_le_pNuclearNorm_of_le hpq hT)
  rwa [ENNReal.toReal_ofReal (ContinuousLinearMap.pNuclearNorm_nonneg p T)] at h

end PNuclearToSumming

/-! ### 3. Pietsch Banach Operator Ideal Structure on $\Pi_p$ and Ideal Bridge -/

section OperatorIdealPackaging

/-- The Pietsch `OperatorIdeal` of absolutely $p$-summing operators ($1 \le p \le \infty$). -/
@[expose]
def absolutelySummingOperatorIdeal (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ContinuousLinearMap.OperatorIdeal.{u} where
  component E F := TauCeti.absolutelySummingOperators ℂ p E F
  smulRight_mem f y := TauCeti.smulRight_mem_absolutelySummingOperators f y
  comp_mem S _ R hT :=
    TauCeti.comp_left_mem_absolutelySummingOperators S
      (TauCeti.comp_right_mem_absolutelySummingOperators hT R)

@[simp, grind =]
theorem mem_absolutelySummingOperatorIdeal_iff (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {T : E →L[ℂ] F} :
    T ∈ (absolutelySummingOperatorIdeal.{u} p).component E F ↔
      T ∈ TauCeti.absolutelySummingOperators ℂ p E F :=
  Iff.rfl

theorem mem_absolutelySummingOperatorIdeal_iff_summingENorm_lt_top (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {T : E →L[ℂ] F} :
    T ∈ (absolutelySummingOperatorIdeal.{u} p).component E F ↔ T.summingENorm p < ∞ :=
  TauCeti.mem_absolutelySummingOperators

/-- The Pietsch `NormedOperatorIdeal` $(\Pi_p, \pi_p)$ ($1 \le p \le \infty$). -/
@[expose]
def absolutelySummingNormedIdeal (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ContinuousLinearMap.NormedOperatorIdeal.{u} where
  toOperatorIdeal := absolutelySummingOperatorIdeal.{u} p
  opNorm T := (T.1.summingENorm p).toReal
  opNorm_add_le S T := by
    have hS : S.1.summingENorm p ≠ ∞ := (TauCeti.mem_absolutelySummingOperators.1 S.2).ne
    have hT : T.1.summingENorm p ≠ ∞ := (TauCeti.mem_absolutelySummingOperators.1 T.2).ne
    calc
      ((S.1 + T.1).summingENorm p).toReal
          ≤ (S.1.summingENorm p + T.1.summingENorm p).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hS, hT⟩)
          (ContinuousLinearMap.summingENorm_add_le S.1 T.1)
      _ = (S.1.summingENorm p).toReal + (T.1.summingENorm p).toReal :=
        ENNReal.toReal_add hS hT
  opNorm_smul c T := by
    change ((c • T.1).summingENorm p).toReal = ‖c‖ * (T.1.summingENorm p).toReal
    rw [ContinuousLinearMap.summingENorm_smul, ENNReal.toReal_mul, toReal_eNorm]
  norm_le_opNorm T := by
    have hT : T.1.summingENorm p ≠ ∞ := (TauCeti.mem_absolutelySummingOperators.1 T.2).ne
    have h := ENNReal.toReal_mono hT (ContinuousLinearMap.enorm_le_summingENorm T.1)
    rwa [toReal_eNorm] at h
  opNorm_smulRight f y := by
    rw [ContinuousLinearMap.summingENorm_smulRight, ENNReal.toReal_mul, toReal_eNorm,
      toReal_eNorm]
  opNorm_comp_le S T R := by
    have hT : T.1.summingENorm p ≠ ∞ := (TauCeti.mem_absolutelySummingOperators.1 T.2).ne
    have hfin : ‖S‖ₑ * T.1.summingENorm p * ‖R‖ₑ ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top eNorm_ne_top hT) eNorm_ne_top
    calc
      ((S.comp (T.1.comp R)).summingENorm p).toReal
          ≤ (‖S‖ₑ * T.1.summingENorm p * ‖R‖ₑ).toReal :=
        ENNReal.toReal_mono hfin (ContinuousLinearMap.summingENorm_comp_comp_le S T.1 R)
      _ = ‖S‖ * (T.1.summingENorm p).toReal * ‖R‖ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_eNorm, toReal_eNorm]

@[simp]
theorem absolutelySummingNormedIdeal_toOperatorIdeal (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (absolutelySummingNormedIdeal.{u} p).toOperatorIdeal =
      absolutelySummingOperatorIdeal.{u} p :=
  rfl

@[simp]
theorem absolutelySummingNormedIdeal_opNorm (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (T : (absolutelySummingOperatorIdeal.{u} p).component E F) :
    (absolutelySummingNormedIdeal.{u} p).opNorm T = (T.1.summingENorm p).toReal :=
  rfl

private def normedCarrierToTauCeti (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (E F : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] :
    (absolutelySummingNormedIdeal.{u} p).Carrier E F ≃ₗᵢ[ℂ]
      TauCeti.AbsolutelySumming ℂ p E F where
  toFun T := TauCeti.AbsolutelySumming.mk'
    ((mem_absolutelySummingOperatorIdeal_iff p).1 T.mem_component)
  invFun T := ⟨T.toContinuousLinearMap, T.toContinuousLinearMap_mem⟩
  left_inv T := by
    apply ContinuousLinearMap.NormedOperatorIdeal.Carrier.ext
    exact TauCeti.AbsolutelySumming.toContinuousLinearMap_mk' _
  right_inv T := by
    apply TauCeti.OperatorGauge.Carrier.ext
    exact TauCeti.AbsolutelySumming.toContinuousLinearMap_mk' _
  map_add' S T := by
    apply TauCeti.OperatorGauge.Carrier.ext
    rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
      TauCeti.AbsolutelySumming.toContinuousLinearMap_mk',
      TauCeti.AbsolutelySumming.toContinuousLinearMap_mk',
      TauCeti.AbsolutelySumming.toContinuousLinearMap_mk',
      ContinuousLinearMap.NormedOperatorIdeal.Carrier.toContinuousLinearMap_add]
  map_smul' c T := by
    apply TauCeti.OperatorGauge.Carrier.ext
    simp only [RingHom.id_apply]
    rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
      TauCeti.AbsolutelySumming.toContinuousLinearMap_mk',
      TauCeti.AbsolutelySumming.toContinuousLinearMap_mk',
      ContinuousLinearMap.NormedOperatorIdeal.Carrier.toContinuousLinearMap_smul]
  norm_map' T := by
    rw [TauCeti.AbsolutelySumming.norm_def,
      ContinuousLinearMap.NormedOperatorIdeal.Carrier.norm_def]
    refine congrArg ENNReal.toReal (congrArg (ContinuousLinearMap.summingENorm p) ?_)
    exact TauCeti.AbsolutelySumming.toContinuousLinearMap_mk' _

/-- The Pietsch `BanachOperatorIdeal` $(\Pi_p, \pi_p)$ ($1 \le p \le \infty$). -/
@[expose]
def absolutelySummingBanachIdeal (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ContinuousLinearMap.BanachOperatorIdeal.{u} where
  toNormedOperatorIdeal := absolutelySummingNormedIdeal.{u} p
  completeSpace E F := by
    refine Metric.complete_of_cauchySeq_tendsto fun s hs ↦ ?_
    let e := normedCarrierToTauCeti.{u} p E F
    have hs' : CauchySeq (fun n ↦ e (s n)) := e.isometry.uniformContinuous.comp_cauchySeq hs
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hs'
    refine ⟨e.symm L, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hL ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist : dist (s n) (e.symm L) = dist (e (s n)) L := by
      simpa [e.apply_symm_apply] using (e.isometry.dist_eq (s n) (e.symm L)).symm
    rw [hdist]
    exact hN n hn

@[simp]
theorem absolutelySummingBanachIdeal_toNormedOperatorIdeal (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (absolutelySummingBanachIdeal.{u} p).toNormedOperatorIdeal =
      absolutelySummingNormedIdeal.{u} p :=
  rfl

@[simp]
theorem absolutelySummingBanachIdeal_toOperatorIdeal (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (absolutelySummingBanachIdeal.{u} p).toOperatorIdeal =
      absolutelySummingOperatorIdeal.{u} p :=
  rfl

@[simp]
theorem absolutelySummingBanachIdeal_opNorm (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (T : (absolutelySummingOperatorIdeal.{u} p).component E F) :
    (absolutelySummingBanachIdeal.{u} p).opNorm T = (T.1.summingENorm p).toReal :=
  rfl

/-- Linear isometric equivalence between the `BanachOperatorIdeal` carrier of
`absolutelySummingBanachIdeal p` and `TauCeti.AbsolutelySumming ℂ p E F`. -/
def absolutelySummingBanachIdealCarrierEquiv (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (E F : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] :
    (absolutelySummingBanachIdeal.{u} p).Carrier E F ≃ₗᵢ[ℂ]
      TauCeti.AbsolutelySumming ℂ p E F :=
  normedCarrierToTauCeti.{u} p E F

theorem absolutelySummingBanachIdealCarrierEquiv_apply (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (T : (absolutelySummingBanachIdeal.{u} p).Carrier E F) :
    absolutelySummingBanachIdealCarrierEquiv.{u} p E F T =
      TauCeti.AbsolutelySumming.mk'
        ((mem_absolutelySummingOperatorIdeal_iff p).1 T.mem_component) := by
  rw [absolutelySummingBanachIdealCarrierEquiv]
  rfl

theorem absolutelySummingBanachIdealCarrierEquiv_symm_apply (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (T : TauCeti.AbsolutelySumming ℂ p E F) :
    (absolutelySummingBanachIdealCarrierEquiv.{u} p E F).symm T =
      ⟨T.toContinuousLinearMap, T.toContinuousLinearMap_mem⟩ := by
  rw [absolutelySummingBanachIdealCarrierEquiv]
  rfl

theorem toContinuousLinearMap_absolutelySummingBanachIdealCarrierEquiv (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (T : (absolutelySummingBanachIdeal.{u} p).Carrier E F) :
    (absolutelySummingBanachIdealCarrierEquiv.{u} p E F T).toContinuousLinearMap =
      T.toContinuousLinearMap := by
  rw [absolutelySummingBanachIdealCarrierEquiv_apply]
  exact TauCeti.AbsolutelySumming.toContinuousLinearMap_mk' _

theorem toContinuousLinearMap_absolutelySummingBanachIdealCarrierEquiv_symm
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (T : TauCeti.AbsolutelySumming ℂ p E F) :
    ((absolutelySummingBanachIdealCarrierEquiv.{u} p E F).symm T).toContinuousLinearMap =
      T.toContinuousLinearMap := by
  rw [absolutelySummingBanachIdealCarrierEquiv_symm_apply]

section TwoSidedIdeal

variable {D E F G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℂ D]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- Two-sided ideal closure for `TauCeti.absolutelySummingOperators`. -/
theorem absolutelySumming_comp_comp_mem (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (S : F →L[ℂ] G) {T : E →L[ℂ] F} (hT : T ∈ TauCeti.absolutelySummingOperators ℂ p E F)
    (R : D →L[ℂ] E) :
    (S.comp T).comp R ∈ TauCeti.absolutelySummingOperators ℂ p D G := by
  rw [ContinuousLinearMap.comp_assoc]
  exact TauCeti.comp_left_mem_absolutelySummingOperators S
    (TauCeti.comp_right_mem_absolutelySummingOperators hT R)

/-- Extended two-sided ideal gauge inequality for `(S.comp T).comp R`. -/
theorem absolutelySumming_comp_comp_summingENorm_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (S : F →L[ℂ] G) (T : E →L[ℂ] F) (R : D →L[ℂ] E) :
    ((S.comp T).comp R).summingENorm p ≤ ‖S‖ₑ * T.summingENorm p * ‖R‖ₑ := by
  rw [ContinuousLinearMap.comp_assoc]
  exact ContinuousLinearMap.summingENorm_comp_comp_le S T R

/-- Real-valued two-sided ideal norm inequality for `(S.comp T).comp R`. -/
theorem absolutelySumming_comp_comp_summingNorm_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (S : F →L[ℂ] G) {T : E →L[ℂ] F} (hT : T ∈ TauCeti.absolutelySummingOperators ℂ p E F)
    (R : D →L[ℂ] E) :
    (((S.comp T).comp R).summingENorm p).toReal ≤ ‖S‖ * (T.summingENorm p).toReal * ‖R‖ := by
  have hT_ne : T.summingENorm p ≠ ∞ := (TauCeti.mem_absolutelySummingOperators.1 hT).ne
  have hfin : ‖S‖ₑ * T.summingENorm p * ‖R‖ₑ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top eNorm_ne_top hT_ne) eNorm_ne_top
  calc
    (((S.comp T).comp R).summingENorm p).toReal
        ≤ (‖S‖ₑ * T.summingENorm p * ‖R‖ₑ).toReal :=
      ENNReal.toReal_mono hfin (absolutelySumming_comp_comp_summingENorm_le p S T R)
    _ = ‖S‖ * (T.summingENorm p).toReal * ‖R‖ := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_eNorm, toReal_eNorm]

/-- Two-sided Pietsch operator-ideal closure and extended/real norm bounds on
`TauCeti.absolutelySummingOperators`. -/
theorem absolutelySumming_twoSided_operatorIdeal (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (S : F →L[ℂ] G) {T : E →L[ℂ] F} (hT : T ∈ TauCeti.absolutelySummingOperators ℂ p E F)
    (R : D →L[ℂ] E) :
    (S.comp T).comp R ∈ TauCeti.absolutelySummingOperators ℂ p D G ∧
      ((S.comp T).comp R).summingENorm p ≤ ‖S‖ₑ * T.summingENorm p * ‖R‖ₑ ∧
      (((S.comp T).comp R).summingENorm p).toReal ≤
        ‖S‖ * (T.summingENorm p).toReal * ‖R‖ :=
  ⟨absolutelySumming_comp_comp_mem p S hT R,
    absolutelySumming_comp_comp_summingENorm_le p S T R,
    absolutelySumming_comp_comp_summingNorm_le p S hT R⟩

/-- Two-sided norm bound on `TauCeti.AbsolutelySumming` via `postcomp` and `precomp`. -/
theorem absolutelySumming_postcomp_precomp_norm_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (S : F →L[ℂ] G) (T : TauCeti.AbsolutelySumming ℂ p E F) (R : D →L[ℂ] E) :
    ‖TauCeti.AbsolutelySumming.postcomp p D S
        (TauCeti.AbsolutelySumming.precomp p F R T)‖ ≤
      ‖S‖ * ‖T‖ * ‖R‖ := by
  calc
    ‖TauCeti.AbsolutelySumming.postcomp p D S
        (TauCeti.AbsolutelySumming.precomp p F R T)‖
        ≤ ‖S‖ * ‖TauCeti.AbsolutelySumming.precomp p F R T‖ :=
      (TauCeti.AbsolutelySumming.postcomp p D S).le_opNorm _ |>.trans
        (mul_le_mul_of_nonneg_right (TauCeti.AbsolutelySumming.norm_postcomp_le S)
          (norm_nonneg _))
    _ ≤ ‖S‖ * (‖R‖ * ‖T‖) := by
      gcongr
      exact (TauCeti.AbsolutelySumming.precomp p F R).le_opNorm T |>.trans
        (mul_le_mul_of_nonneg_right (TauCeti.AbsolutelySumming.norm_precomp_le R)
          (norm_nonneg _))
    _ = ‖S‖ * ‖T‖ * ‖R‖ := by ring

end TwoSidedIdeal

section IdealInclusion

/-- Ideal inclusion $\mathcal{N}_p \le \Pi_p$ ($1 \le p < \infty$). -/
theorem pNuclearIdeal_le_absolutelySummingOperatorIdeal (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ∞) :
    ContinuousLinearMap.pNuclearIdeal.{u} p hp ≤ absolutelySummingOperatorIdeal.{u} p :=
  fun {_ _} _ _ _ _ _ _ _ hT ↦ isPNuclear_implies_absolutelySumming hT

/-- Exponent monotonicity of the Pietsch operator ideal $\Pi_p \le \Pi_q$
($1 \le p \le q \le \infty$). -/
theorem absolutelySummingOperatorIdeal_mono {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) :
    absolutelySummingOperatorIdeal.{u} p ≤ absolutelySummingOperatorIdeal.{u} q :=
  fun {_ _} _ _ _ _ _ _ _ hT ↦ TauCeti.absolutelySummingOperators_le_of_exponent_le hpq hT

/-- Ideal inclusion $\mathcal{N}_p \le \Pi_q$ for $1 \le p < \infty$ and $p \le q \le \infty$. -/
theorem pNuclearIdeal_le_absolutelySummingOperatorIdeal_of_le {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ∞) (hpq : p ≤ q) :
    ContinuousLinearMap.pNuclearIdeal.{u} p hp ≤ absolutelySummingOperatorIdeal.{u} q :=
  fun {_ _} _ _ _ _ _ _ _ hT ↦ isPNuclear_implies_absolutelySumming_of_le hpq hT

/-- The canonical contractive linear inclusion from the $p$-nuclear Banach ideal carrier into
`TauCeti.AbsolutelySumming ℂ p E F`. -/
def pNuclearToAbsolutelySummingCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (E F : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] :
    (ContinuousLinearMap.pNuclearBanachIdeal.{u} p hp).Carrier E F →L[ℂ]
      TauCeti.AbsolutelySumming ℂ p E F :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ TauCeti.AbsolutelySumming.mk'
        (isPNuclear_implies_absolutelySumming T.mem_component)
      map_add' := fun S T ↦ by
        apply TauCeti.OperatorGauge.Carrier.ext
        rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
          TauCeti.AbsolutelySumming.toContinuousLinearMap_mk',
          TauCeti.AbsolutelySumming.toContinuousLinearMap_mk',
          TauCeti.AbsolutelySumming.toContinuousLinearMap_mk',
          ContinuousLinearMap.NormedOperatorIdeal.Carrier.toContinuousLinearMap_add]
      map_smul' := fun c T ↦ by
        apply TauCeti.OperatorGauge.Carrier.ext
        simp only [RingHom.id_apply]
        rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
          TauCeti.AbsolutelySumming.toContinuousLinearMap_mk',
          TauCeti.AbsolutelySumming.toContinuousLinearMap_mk',
          ContinuousLinearMap.NormedOperatorIdeal.Carrier.toContinuousLinearMap_smul] }
    1 fun T ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, TauCeti.AbsolutelySumming.norm_def,
        TauCeti.AbsolutelySumming.toContinuousLinearMap_mk',
        ContinuousLinearMap.NormedOperatorIdeal.Carrier.norm_def]
      exact summingNorm_le_pNuclearNorm T.mem_component

theorem pNuclearToAbsolutelySummingCLM_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (T : (ContinuousLinearMap.pNuclearBanachIdeal.{u} p hp).Carrier E F) :
    pNuclearToAbsolutelySummingCLM p hp E F T =
      TauCeti.AbsolutelySumming.mk' (isPNuclear_implies_absolutelySumming T.mem_component) := by
  rw [pNuclearToAbsolutelySummingCLM]
  rfl

@[simp]
theorem toContinuousLinearMap_pNuclearToAbsolutelySummingCLM (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (T : (ContinuousLinearMap.pNuclearBanachIdeal.{u} p hp).Carrier E F) :
    (pNuclearToAbsolutelySummingCLM p hp E F T).toContinuousLinearMap =
      T.toContinuousLinearMap := by
  rw [pNuclearToAbsolutelySummingCLM_apply]
  exact TauCeti.AbsolutelySumming.toContinuousLinearMap_mk' _

/-- The inclusion `pNuclearToAbsolutelySummingCLM` is a contraction (`‖·‖ ≤ 1`). -/
theorem norm_pNuclearToAbsolutelySummingCLM_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (E F : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] :
    ‖pNuclearToAbsolutelySummingCLM p hp E F‖ ≤ 1 := by
  rw [pNuclearToAbsolutelySummingCLM]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The inclusion `pNuclearToAbsolutelySummingCLM` is injective. -/
theorem pNuclearToAbsolutelySummingCLM_injective (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (E F : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] :
    Function.Injective (pNuclearToAbsolutelySummingCLM p hp E F) := by
  intro S T hST
  apply ContinuousLinearMap.NormedOperatorIdeal.Carrier.ext
  have h := congrArg TauCeti.OperatorGauge.Carrier.toContinuousLinearMap hST
  simpa using h

/-- Compatibility of `pNuclearToAbsolutelySummingCLM` with `TauCeti.AbsolutelySumming.postcomp`. -/
theorem postcomp_pNuclearToAbsolutelySummingCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {E F G : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (A : F →L[ℂ] G)
    (T : (ContinuousLinearMap.pNuclearBanachIdeal.{u} p hp).Carrier E F) :
    TauCeti.AbsolutelySumming.postcomp p E A (pNuclearToAbsolutelySummingCLM p hp E F T) =
      pNuclearToAbsolutelySummingCLM p hp E G
        ⟨A.comp T.toContinuousLinearMap,
          ContinuousLinearMap.IsPNuclearOperator.clm_comp T.mem_component A⟩ := by
  apply TauCeti.OperatorGauge.Carrier.ext
  simp

/-- Compatibility of `pNuclearToAbsolutelySummingCLM` with `TauCeti.AbsolutelySumming.precomp`. -/
theorem precomp_pNuclearToAbsolutelySummingCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {D E F : Type u} [NormedAddCommGroup D] [NormedSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (B : D →L[ℂ] E)
    (T : (ContinuousLinearMap.pNuclearBanachIdeal.{u} p hp).Carrier E F) :
    TauCeti.AbsolutelySumming.precomp p F B (pNuclearToAbsolutelySummingCLM p hp E F T) =
      pNuclearToAbsolutelySummingCLM p hp D F
        ⟨T.toContinuousLinearMap.comp B,
          ContinuousLinearMap.IsPNuclearOperator.comp_clm T.mem_component B⟩ := by
  apply TauCeti.OperatorGauge.Carrier.ext
  simp

/-- Compatibility of `pNuclearToAbsolutelySummingCLM` with
`TauCeti.AbsolutelySumming.inclusion` across exponents `p ≤ q < ∞`. -/
theorem inclusion_pNuclearToAbsolutelySummingCLM {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp : p ≠ ∞) (hq : q ≠ ∞) (hpq : p ≤ q)
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (T : (ContinuousLinearMap.pNuclearBanachIdeal.{u} p hp).Carrier E F) :
    TauCeti.AbsolutelySumming.inclusion ℂ E F hpq
        (pNuclearToAbsolutelySummingCLM p hp E F T) =
      pNuclearToAbsolutelySummingCLM q hq E F
        ⟨T.toContinuousLinearMap,
          ContinuousLinearMap.IsPNuclearOperator.mono_exponent hpq hq T.mem_component⟩ := by
  apply TauCeti.OperatorGauge.Carrier.ext
  simp

end IdealInclusion

end OperatorIdealPackaging

/-! ### 4. Concrete Non-Vacuity, Sharpness, and Non-Membership Witnesses -/

section Witnesses

/-- Rank-one sharpness witness: the $p$-summing norm and $p$-nuclear norm coincide on every
rank-one operator `f.smulRight y` (both equal `‖f‖ * ‖y‖`). -/
theorem smulRight_summingNorm_eq_pNuclearNorm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : StrongDual ℂ E) (y : F) :
    ((f.smulRight y).summingENorm p).toReal = (f.smulRight y).pNuclearNorm p := by
  rw [ContinuousLinearMap.summingENorm_smulRight, ENNReal.toReal_mul, toReal_eNorm, toReal_eNorm,
    ContinuousLinearMap.pNuclearNorm_smulRight]

/-- Extended rank-one equality
`(f.smulRight y).summingENorm p = ENNReal.ofReal ((f.smulRight y).pNuclearNorm p)`. -/
theorem smulRight_summingENorm_eq_ofReal_pNuclearNorm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : StrongDual ℂ E) (y : F) :
    (f.smulRight y).summingENorm p = ENNReal.ofReal ((f.smulRight y).pNuclearNorm p) := by
  rw [ContinuousLinearMap.summingENorm_smulRight, ContinuousLinearMap.pNuclearNorm_smulRight,
    ← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_mul (norm_nonneg f)]

/-- Positive witness on `ℂ`: `ContinuousLinearMap.id ℂ ℂ` is both $p$-nuclear and absolutely
$p$-summing, with both norms equal to `1`. -/
theorem id_complex_pNuclear_and_absolutelySumming_witness (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (ContinuousLinearMap.id ℂ ℂ).IsPNuclearOperator p ∧
      ContinuousLinearMap.id ℂ ℂ ∈ TauCeti.absolutelySummingOperators ℂ p ℂ ℂ ∧
      ((ContinuousLinearMap.id ℂ ℂ).summingENorm p).toReal = 1 ∧
      (ContinuousLinearMap.id ℂ ℂ).pNuclearNorm p = 1 := by
  have hpNuc : (ContinuousLinearMap.id ℂ ℂ).IsPNuclearOperator p :=
    ContinuousLinearMap.id_complex_isPNuclearOperator p
  have hpNorm : (ContinuousLinearMap.id ℂ ℂ).pNuclearNorm p = 1 :=
    ContinuousLinearMap.pNuclearNorm_id_complex p
  have hid : ContinuousLinearMap.id ℂ ℂ =
      (ContinuousLinearMap.id ℂ ℂ).smulRight (1 : ℂ) :=
    ContinuousLinearMap.ext fun z ↦ by simp
  have hsum : ((ContinuousLinearMap.id ℂ ℂ).summingENorm p).toReal = 1 := by
    rw [hid, smulRight_summingNorm_eq_pNuclearNorm, ← hid, hpNorm]
  exact ⟨hpNuc, isPNuclear_implies_absolutelySumming hpNuc, hsum, hpNorm⟩

/-- Nontrivial diagonal witness on `lp.single p 0 1`: $p$-nuclear and absolutely $p$-summing
with both ideal norms equal to `1`. -/
theorem diagInftyToLp_single_witness (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    let lam : lp (fun _ : ℕ ↦ ℂ) p := lp.single p 0 1
    (lp.diagInftyToLp p lam).IsPNuclearOperator p ∧
      lp.diagInftyToLp p lam ∈
        TauCeti.absolutelySummingOperators ℂ p (lp (fun _ : ℕ ↦ ℂ) ∞) (lp (fun _ : ℕ ↦ ℂ) p) ∧
      ((lp.diagInftyToLp p lam).summingENorm p).toReal = 1 ∧
      (lp.diagInftyToLp p lam).pNuclearNorm p = 1 := by
  intro lam
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  have hnorm : ‖lam‖ = 1 := by
    simpa [lam] using lp.norm_single (E := fun _ : ℕ ↦ ℂ) hp0 0 (1 : ℂ)
  refine ⟨diagInftyToLp_isPNuclearOperator p lam, diagInftyToLp_mem_absolutelySumming p lam, ?_, ?_⟩
  · rw [diagInftyToLp_summingNorm_eq_lpNorm, hnorm]
  · rw [diagInftyToLp_pNuclearNorm_eq_lpNorm, hnorm]

/-- Two-term diagonal witness `lp.single p 0 1 + lp.single p 1 (2⁻¹)` in `ℓ^p(ℕ, ℂ)`. -/
theorem diagInftyToLp_twoTerm_witness (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    let lam : lp (fun _ : ℕ ↦ ℂ) p := lp.single p 0 1 + lp.single p 1 (2⁻¹ : ℂ)
    (lp.diagInftyToLp p lam).IsPNuclearOperator p ∧
      lp.diagInftyToLp p lam ∈
        TauCeti.absolutelySummingOperators ℂ p (lp (fun _ : ℕ ↦ ℂ) ∞) (lp (fun _ : ℕ ↦ ℂ) p) ∧
      ((lp.diagInftyToLp p lam).summingENorm p).toReal = (lp.diagInftyToLp p lam).pNuclearNorm p ∧
      1 ≤ ((lp.diagInftyToLp p lam).summingENorm p).toReal := by
  intro lam
  refine ⟨diagInftyToLp_isPNuclearOperator p lam, diagInftyToLp_mem_absolutelySumming p lam,
    diagInftyToLp_summingNorm_eq_pNuclearNorm p lam, ?_⟩
  rw [diagInftyToLp_summingNorm_eq_lpNorm]
  have hpne : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have h0 : ‖lam 0‖ ≤ ‖lam‖ := lp.norm_apply_le_norm hpne lam 0
  have hval0 : lam 0 = 1 := by simp [lam, lp.single_apply]
  simpa [hval0] using h0

/-- Infinite-support geometric diagonal witness `n ↦ (2⁻¹ : ℂ) ^ n` in `ℓ^p(ℕ, ℂ)`:
$p$-nuclear, absolutely $p$-summing, non-zero on every coordinate, and satisfying exact equality
`π_p = ν_p = ‖lam‖ ≥ 1`. -/
theorem diagInftyToLp_geom_witness (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ lam : lp (fun _ : ℕ ↦ ℂ) p,
      (∀ n : ℕ, lam n ≠ 0) ∧
      (lp.diagInftyToLp p lam).IsPNuclearOperator p ∧
      lp.diagInftyToLp p lam ∈
        TauCeti.absolutelySummingOperators ℂ p (lp (fun _ : ℕ ↦ ℂ) ∞) (lp (fun _ : ℕ ↦ ℂ) p) ∧
      ((lp.diagInftyToLp p lam).summingENorm p).toReal = (lp.diagInftyToLp p lam).pNuclearNorm p ∧
      1 ≤ ((lp.diagInftyToLp p lam).summingENorm p).toReal := by
  have hpne : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hmem : Memℓp (fun n : ℕ ↦ ((2⁻¹ : ℝ) : ℂ) ^ n) p :=
    Memℓp.of_norm_le_geometric (C := 1) (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
      (fun n ↦ by simp) hpne
  let lam : lp (fun _ : ℕ ↦ ℂ) p := ⟨fun n : ℕ ↦ ((2⁻¹ : ℝ) : ℂ) ^ n, hmem⟩
  refine ⟨lam, fun n ↦ pow_ne_zero n (by norm_num),
    diagInftyToLp_isPNuclearOperator p lam, diagInftyToLp_mem_absolutelySumming p lam,
    diagInftyToLp_summingNorm_eq_pNuclearNorm p lam, ?_⟩
  rw [diagInftyToLp_summingNorm_eq_lpNorm]
  have h0 : ‖lam 0‖ ≤ ‖lam‖ := lp.norm_apply_le_norm hpne lam 0
  simpa [lam] using h0

private lemma piLp_norm_le_of_two_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hp : p ≠ ∞)
    {n : ℕ} (v : Fin n → ℂ) :
    ‖WithLp.toLp p v‖ ≤ ‖WithLp.toLp 2 v‖ := by
  by_cases hv : ‖WithLp.toLp 2 v‖ = 0
  · have hv0 : WithLp.toLp 2 v = 0 := norm_eq_zero.1 hv
    have hvk (k : Fin n) : v k = 0 := congrArg (fun x : PiLp 2 (fun _ : Fin n ↦ ℂ) ↦ x k) hv0
    have hpv0 : WithLp.toLp p v = 0 := by ext k; exact hvk k
    simp [hv, hpv0]
  · have hpos : 0 < ‖WithLp.toLp 2 v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
    have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
    have hp2_real : (2 : ℝ) ≤ p.toReal := by
      simpa using ENNReal.toReal_mono hp hp2
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have hnorm2 : ∑ k : Fin n, (‖v k‖ / ‖WithLp.toLp 2 v‖) ^ (2 : ℝ) = 1 := by
      have hsq : ∑ k : Fin n, ‖v k‖ ^ (2 : ℝ) = ‖WithLp.toLp 2 v‖ ^ (2 : ℝ) := by
        simp [PiLp.norm_sq_eq_of_L2]
      calc
        ∑ k : Fin n, (‖v k‖ / ‖WithLp.toLp 2 v‖) ^ (2 : ℝ)
            = ∑ k : Fin n, ‖v k‖ ^ (2 : ℝ) / ‖WithLp.toLp 2 v‖ ^ (2 : ℝ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Real.div_rpow (norm_nonneg _) hpos.le]
        _ = (∑ k : Fin n, ‖v k‖ ^ (2 : ℝ)) / ‖WithLp.toLp 2 v‖ ^ (2 : ℝ) := by
          rw [← Finset.sum_div]
        _ = 1 := by rw [hsq, div_self (Real.rpow_pos_of_pos hpos _).ne']
    have hle1 (k : Fin n) : ‖v k‖ / ‖WithLp.toLp 2 v‖ ≤ 1 := by
      rw [div_le_one hpos]
      exact PiLp.norm_apply_le (WithLp.toLp 2 v) k
    have hsum_p_le : ∑ k : Fin n, (‖v k‖ / ‖WithLp.toLp 2 v‖) ^ p.toReal ≤ 1 := by
      rw [← hnorm2]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      exact Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (norm_nonneg _) hpos.le)
        (hle1 k) h2pos.le hp2_real
    have hdiv_rpow : (‖WithLp.toLp p v‖ / ‖WithLp.toLp 2 v‖) ^ p.toReal ≤ 1 := by
      rw [Real.div_rpow (norm_nonneg _) hpos.le, norm_toLp_rpow_eq_sum hp0]
      calc
        (∑ k : Fin n, ‖v k‖ ^ p.toReal) / ‖WithLp.toLp 2 v‖ ^ p.toReal
            = ∑ k : Fin n, ‖v k‖ ^ p.toReal / ‖WithLp.toLp 2 v‖ ^ p.toReal :=
          Finset.sum_div _ _ _
        _ = ∑ k : Fin n, (‖v k‖ / ‖WithLp.toLp 2 v‖) ^ p.toReal :=
          Finset.sum_congr rfl fun k _ ↦ (Real.div_rpow (norm_nonneg _) hpos.le p.toReal).symm
        _ ≤ 1 := hsum_p_le
    have hdiv_le : ‖WithLp.toLp p v‖ / ‖WithLp.toLp 2 v‖ ≤ 1 := by
      rw [← Real.rpow_le_rpow_iff (div_nonneg (norm_nonneg _) hpos.le) zero_le_one hp0,
        Real.one_rpow]
      exact hdiv_rpow
    rwa [div_le_one hpos] at hdiv_le

private lemma weakLpNorm_lp_two_basis_le_one {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hp : p ≠ ∞)
    (n : ℕ) :
    weakLpNorm (𝕜 := ℂ) p (fun k : Fin n ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 (k : ℕ) (1 : ℂ)) ≤
      1 := by
  rw [TauCeti.weakLpNorm_le_iff _ _ zero_le_one]
  intro f
  rw [one_mul]
  have h1 : ‖WithLp.toLp p (fun k : Fin n ↦ f (lp.single (E := fun _ : ℕ ↦ ℂ) 2 (k : ℕ) (1 : ℂ)))‖ ≤
      ‖WithLp.toLp 2 (fun k : Fin n ↦ f (lp.single (E := fun _ : ℕ ↦ ℂ) 2 (k : ℕ) (1 : ℂ)))‖ :=
    piLp_norm_le_of_two_le hp2 hp _
  refine h1.trans ?_
  have h2sq : ∑ k : Fin n, ‖f (lp.single (E := fun _ : ℕ ↦ ℂ) 2 (k : ℕ) (1 : ℂ))‖ ^ (2 : ℝ) ≤
      ‖f‖ ^ (2 : ℝ) := by
    have hsum := ContinuousLinearMap.sum_norm_lp_single_rpow_le (p := 2) (q := 2)
      (by simp) f (Finset.range n)
    simp only [ENNReal.toReal_ofNat] at hsum
    have hfin : ∑ k : Fin n, ‖f (lp.single (E := fun _ : ℕ ↦ ℂ) 2 (k : ℕ) (1 : ℂ))‖ ^ (2 : ℝ) =
        ∑ k ∈ Finset.range n, ‖f (lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ))‖ ^ (2 : ℝ) := by
      rw [Finset.sum_range]
    rw [hfin]
    exact hsum
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg f) h2pos,
    norm_toLp_rpow_eq_sum h2pos]
  simpa using h2sq

private lemma summingENorm_id_lp_two_eq_top_of_two_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp2 : 2 ≤ p) (hp : p ≠ ∞) :
    (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).summingENorm p = ∞ := by
  by_contra hne
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  set T := ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2)
  set C : ℝ := (T.summingENorm p).toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have hbound : T.summingENorm p ≤ ENNReal.ofReal C := by rw [ENNReal.ofReal_toReal hne]
  have hfor := (ContinuousLinearMap.summingENorm_le_ofReal_iff hC).1 hbound
  obtain ⟨n, hn⟩ := exists_nat_gt (C ^ p.toReal)
  let e : Fin n → lp (fun _ : ℕ ↦ ℂ) 2 := fun k ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 (k : ℕ) (1 : ℂ)
  have he_norm : ‖WithLp.toLp p (fun k : Fin n ↦ T (e k))‖ ^ p.toReal = n := by
    rw [norm_toLp_rpow_eq_sum hp0]
    have hterm (k : Fin n) : ‖T (e k)‖ ^ p.toReal = 1 := by
      have hsingle : ‖e k‖ = 1 := by
        rw [show e k = lp.single (E := fun _ : ℕ ↦ ℂ) 2 (k : ℕ) (1 : ℂ) from rfl,
          lp.norm_single (E := fun _ : ℕ ↦ ℂ) (p := 2) (by norm_num) (k : ℕ) (1 : ℂ), norm_one]
      simp [T, hsingle]
    simp [hterm]
  have hw := weakLpNorm_lp_two_basis_le_one hp2 hp n
  have hle : ‖WithLp.toLp p (fun k : Fin n ↦ T (e k))‖ ≤ C :=
    (hfor n e).trans (mul_le_of_le_one_right hC hw)
  have hle_rpow : (n : ℝ) ≤ C ^ p.toReal := by
    rw [← he_norm]
    exact Real.rpow_le_rpow (norm_nonneg _) hle hp0.le
  linarith

/-- Infinite-dimensional sharpness witness: for every finite exponent `1 ≤ p < ∞`, the identity
operator on `ℓ²(ℕ, ℂ)` has infinite $p$-summing gauge. -/
theorem id_lp_two_summingENorm_eq_top {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).summingENorm p = ∞ := by
  rcases le_or_gt 2 p with hp2 | hp2
  · exact summingENorm_id_lp_two_eq_top_of_two_le hp2 hp
  · have h2top : (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).summingENorm 2 = ∞ :=
      summingENorm_id_lp_two_eq_top_of_two_le le_rfl (by simp)
    have hle := ContinuousLinearMap.summingENorm_le_summingENorm_of_exponent_le hp2.le
      (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2))
    rw [h2top, top_le_iff] at hle
    exact hle

/-- Infinite-dimensional non-membership witness: for every finite exponent `1 ≤ p < ∞`, the
identity operator on `ℓ²(ℕ, ℂ)` is not absolutely $p$-summing. -/
theorem not_mem_absolutelySummingOperators_id_lp_two {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∉
      TauCeti.absolutelySummingOperators ℂ p (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2) := by
  rw [TauCeti.mem_absolutelySummingOperators, id_lp_two_summingENorm_eq_top hp]
  exact lt_irrefl ∞

/-- Ideal-level non-membership witness: `ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2)` does
not lie in `(absolutelySummingOperatorIdeal.{0} p).component _ _` for any `1 ≤ p < ∞`. -/
theorem id_lp_two_notMem_absolutelySummingOperatorIdeal {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∉
      (absolutelySummingOperatorIdeal.{0} p).component
        (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2) :=
  not_mem_absolutelySummingOperators_id_lp_two hp

end Witnesses

end Analysis.PietschSummingInterop

end
