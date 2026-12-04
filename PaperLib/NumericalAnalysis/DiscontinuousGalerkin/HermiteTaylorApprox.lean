module

public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.IntervalBrokenPoly
public import PaperLib.NumericalAnalysis.FiniteElement.SpaceTimePrism.Inverse

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Local Hermite--Taylor Approximation, Inverse Estimates, and Fourth-Order Broken IBP

This module builds on `PaperLib.NumericalAnalysis.DiscontinuousGalerkin.IntervalBrokenPoly` and
`PaperLib.NumericalAnalysis.FiniteElement.SpaceTimePrism.Inverse` to establish:

1. **Higher-order polynomial inverse estimates on `D_k(ℰ_h)`**:
   cellwise `L²`-seminorm and endpoint-trace inverse inequalities for arbitrary derivative orders
   `j ≥ 0` of polynomials in `Polynomial.degreeLE ℝ k` on `(a, b)`, induced by iterating the 1D
   `H¹ → L²` and `L^∞ → L²` inverse inequalities from
   `PaperLib.NumericalAnalysis.FiniteElement.SpaceTimePrism.Inverse`.
2. **Fourth-order broken integration by parts on `BrokenHs hx s` (`s ≥ 4`)**:
   proving for any `u, v ∈ BrokenHs hx s` with `s ≥ 4` the exact identity expressing
   `∑_i ∫_{I_i} u^{(4)} v` in terms of `∑_i ∫_{I_i} u'' v''` and mesh-interface jump/average
   pairings at `x_0, …, x_N`.
3. **Local Hermite--Taylor approximation on `(a, b)` for `s > 7/2` and `k ≥ 3`**:
   constructing for every `u ∈ IntervalHs a b s` a polynomial `P ∈ Polynomial.degreeLE ℝ k` that
   matches the endpoint traces `(u(a), u(b), u'(a), u'(b))` and satisfies optimal `h^{μ - j}`
   approximation bounds (`h = b - a`, `μ = min((k : ℝ) + 1, s)`) for derivative orders `j ≤ 3` in
   `L²(a, b)` and for endpoint trace derivatives `j ≤ 3`.

## Main declarations

* `exists_setIntegral_Ioo_iteratedDeriv_poly_sq_le`, `exists_eval_iteratedDeriv_poly_sq_le`
* `sum_cell_fourthDeriv_mul_eq_bilinear_ibp`
* `exists_hermiteTaylorPoly_approx`
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib Set TopologicalSpace
open scoped ENNReal NNReal Polynomial

namespace NumericalAnalysis.DiscontinuousGalerkin

/-! ### 1. Higher-Order Polynomial Inverse Inequalities on Intervals -/

private lemma derivative_iterate_mem_degreeLE (k : ℕ) :
    ∀ (j : ℕ) {p : ℝ[X]}, p ∈ Polynomial.degreeLE ℝ k →
      (Polynomial.derivative^[j] p) ∈ Polynomial.degreeLE ℝ k
  | 0, _, hp => hp
  | j + 1, p, hp => by
      rw [Function.iterate_succ, Function.comp_apply]
      refine derivative_iterate_mem_degreeLE k j ?_
      rw [Polynomial.mem_degreeLE] at hp ⊢
      exact Polynomial.degree_derivative_le.trans hp

private lemma deriv_eval_eq_eval_derivative (p : ℝ[X]) (t : ℝ) :
    deriv (fun x ↦ p.eval x) t = p.derivative.eval t :=
  (p.hasDerivAt t).deriv

/-- **Higher-order 1D polynomial `H^j → L²` inverse inequality**: for each polynomial degree `k`
and derivative order `j`, there exists `C > 0` depending only on `(k, j)` such that for every
nonempty interval `a < b` and `p ∈ Polynomial.degreeLE ℝ k`,
`∫_{a}^{b} ((p^{(j)})(t))² dt ≤ C (b - a)^{-2j} ∫_{a}^{b} (p(t))² dt`. -/
theorem exists_setIntegral_Ioo_iteratedDeriv_poly_sq_le (k : ℕ) :
    ∀ (j : ℕ), ∃ C > 0, ∀ {a b : ℝ}, a < b → ∀ p ∈ Polynomial.degreeLE ℝ k,
      ∫ t in Ioo a b, ((Polynomial.derivative^[j] p).eval t) ^ 2 ≤
        C * ((b - a)⁻¹) ^ (2 * j) * ∫ t in Ioo a b, (p.eval t) ^ 2
  | 0 => ⟨1, one_pos, fun _ _ _ ↦ by simp⟩
  | j + 1 => by
      obtain ⟨C₁, hC₁, hinv₁⟩ := Polynomial.exists_setIntegral_Ioo_deriv_sq_le k
      obtain ⟨C_j, hC_j, hinv_j⟩ := exists_setIntegral_Ioo_iteratedDeriv_poly_sq_le k j
      refine ⟨C₁ * C_j, mul_pos hC₁ hC_j, fun {a b} hab p hp ↦ ?_⟩
      have hpj : (Polynomial.derivative^[j] p) ∈ Polynomial.degreeLE ℝ k :=
        derivative_iterate_mem_degreeLE k j hp
      have hstep := hinv₁ hab (Polynomial.derivative^[j] p) hpj
      simp_rw [deriv_eval_eq_eval_derivative,
        ← Function.iterate_succ_apply' Polynomial.derivative j p] at hstep
      have hj_bd := hinv_j hab p hp
      calc ∫ t in Ioo a b, ((Polynomial.derivative^[j + 1] p).eval t) ^ 2
          ≤ C₁ * (b - a)⁻¹ ^ 2 *
              ∫ t in Ioo a b, ((Polynomial.derivative^[j] p).eval t) ^ 2 := hstep
        _ ≤ C₁ * (b - a)⁻¹ ^ 2 *
              (C_j * (b - a)⁻¹ ^ (2 * j) * ∫ t in Ioo a b, (p.eval t) ^ 2) :=
            mul_le_mul_of_nonneg_left hj_bd (by positivity)
        _ = C₁ * C_j * (b - a)⁻¹ ^ (2 * (j + 1)) * ∫ t in Ioo a b, (p.eval t) ^ 2 := by
            rw [Nat.mul_succ, pow_add]; ring

/-- **Higher-order 1D polynomial `W^{j,∞} → L²` trace inverse inequality**: for each degree `k`
and derivative order `j`, there exists `C > 0` depending only on `(k, j)` such that for every
`a < b`, `p ∈ Polynomial.degreeLE ℝ k`, and `t ∈ [a, b]`,
`((p^{(j)})(t))² ≤ C (b - a)^{-(2j + 1)} ∫_{a}^{b} (p(s))² ds`. -/
theorem exists_eval_iteratedDeriv_poly_sq_le (k j : ℕ) :
    ∃ C > 0, ∀ {a b : ℝ}, a < b → ∀ p ∈ Polynomial.degreeLE ℝ k, ∀ t ∈ Icc a b,
      ((Polynomial.derivative^[j] p).eval t) ^ 2 ≤
        C * ((b - a)⁻¹) ^ (2 * j + 1) * ∫ s in Ioo a b, (p.eval s) ^ 2 := by
  obtain ⟨C₀, hC₀, hsup⟩ := Polynomial.exists_eval_sq_le_setIntegral_Ioo k
  obtain ⟨C_j, hC_j, hinv_j⟩ := exists_setIntegral_Ioo_iteratedDeriv_poly_sq_le k j
  refine ⟨C₀ * C_j, mul_pos hC₀ hC_j, fun {a b} hab p hp t ht ↦ ?_⟩
  have hpj : (Polynomial.derivative^[j] p) ∈ Polynomial.degreeLE ℝ k :=
    derivative_iterate_mem_degreeLE k j hp
  calc ((Polynomial.derivative^[j] p).eval t) ^ 2
      ≤ C₀ * (b - a)⁻¹ * ∫ s in Ioo a b, ((Polynomial.derivative^[j] p).eval s) ^ 2 :=
        hsup hab _ hpj t ht
    _ ≤ C₀ * (b - a)⁻¹ * (C_j * (b - a)⁻¹ ^ (2 * j) * ∫ s in Ioo a b, (p.eval s) ^ 2) :=
        mul_le_mul_of_nonneg_left (hinv_j hab p hp) (by positivity)
    _ = C₀ * C_j * (b - a)⁻¹ ^ (2 * j + 1) * ∫ s in Ioo a b, (p.eval s) ^ 2 := by
        rw [pow_succ]; ring

/-! ### 2. Fourth-Order Single-Interval and Broken Integration by Parts -/

private def wkpFirstOrderSlice {a b : ℝ} :
    (m l : ℕ) → TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 m →
      TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2
  | 0, _, _ => 0
  | m + 1, 0, w => TauCeti.Wkp.firstOrder m w
  | m + 1, l + 1, w => wkpFirstOrderSlice m l (wkpIntervalDerivStep a b m w)

private lemma wkpFirstOrderSlice_props {a b : ℝ} (hab : a < b) :
    ∀ (m l : ℕ) (_ : l + 1 ≤ m) (w : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 m),
      wkpIntervalDeriv a b m l w = TauCeti.W1p.value (wkpFirstOrderSlice m l w) ∧
      wkpIntervalDeriv a b m (l + 1) w = TauCeti.W1p.gradient (wkpFirstOrderSlice m l w) ∧
      wkpIntervalTrace hab m l w =
        TauCeti.W1p.intervalRepresentativeL hab (wkpFirstOrderSlice m l w)
  | m + 1, 0, _, w => by
      dsimp [wkpFirstOrderSlice]
      refine ⟨?_, ?_, ?_⟩
      · rw [wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply, TauCeti.Wkp.value_firstOrder]
      · rw [wkpIntervalDeriv_succ_succ, ContinuousLinearMap.comp_apply, wkpIntervalDeriv_zero,
          TauCeti.Wkp.valueL_apply, wkpIntervalDerivStep_def]
      · rw [wkpIntervalTrace_succ_zero, ContinuousLinearMap.comp_apply,
          TauCeti.Wkp.firstOrderL_apply]
  | m + 1, l + 1, hl, w => by
      dsimp [wkpFirstOrderSlice]
      obtain ⟨hval, hgrad, htr⟩ :=
        wkpFirstOrderSlice_props hab m l (Nat.le_of_succ_le_succ hl) (wkpIntervalDerivStep a b m w)
      refine ⟨?_, ?_, ?_⟩
      · rw [wkpIntervalDeriv_succ_succ, ContinuousLinearMap.comp_apply, hval]
      · rw [wkpIntervalDeriv_succ_succ, ContinuousLinearMap.comp_apply, hgrad]
      · rw [wkpIntervalTrace_succ_succ, ContinuousLinearMap.comp_apply, htr]

private lemma wkpInterval_step_ibp {a b : ℝ} (hab : a < b) (m j k : ℕ)
    (hj : j + 1 ≤ m) (hk : k + 1 ≤ m)
    (u v : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 m) :
    ∫ t in Ioo a b, wkpIntervalDeriv a b m (j + 1) u t * wkpIntervalDeriv a b m k v t =
      wkpIntervalTrace hab m j u ⟨b, right_mem_Icc.mpr hab.le⟩ *
          wkpIntervalTrace hab m k v ⟨b, right_mem_Icc.mpr hab.le⟩ -
        wkpIntervalTrace hab m j u ⟨a, left_mem_Icc.mpr hab.le⟩ *
          wkpIntervalTrace hab m k v ⟨a, left_mem_Icc.mpr hab.le⟩ -
      ∫ t in Ioo a b, wkpIntervalDeriv a b m j u t * wkpIntervalDeriv a b m (k + 1) v t := by
  obtain ⟨hu_val, hu_grad, hu_tr⟩ := wkpFirstOrderSlice_props hab m j hj u
  obtain ⟨hv_val, hv_grad, hv_tr⟩ := wkpFirstOrderSlice_props hab m k hk v
  set u₁ := wkpFirstOrderSlice m j u
  set v₁ := wkpFirstOrderSlice m k v
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hab v₁ u₁
  rw [TauCeti.W1p.intervalTraceL_apply, TauCeti.W1p.intervalTraceL_apply] at hibp
  have hae_L : (fun t ↦ wkpIntervalDeriv a b m (j + 1) u t * wkpIntervalDeriv a b m k v t) =ᵐ[
      volume.restrict (Ioo a b)]
      fun t ↦ TauCeti.W1p.intervalRepresentativeL hab v₁ (projIcc a b hab.le t) *
        TauCeti.W1p.gradient u₁ t := by
    rw [hu_grad, hv_val]
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab v₁] with t ht
    rw [ht]; ring
  have hae_R : (fun t ↦ wkpIntervalDeriv a b m j u t * wkpIntervalDeriv a b m (k + 1) v t) =ᵐ[
      volume.restrict (Ioo a b)]
      fun t ↦ TauCeti.W1p.gradient v₁ t *
        TauCeti.W1p.intervalRepresentativeL hab u₁ (projIcc a b hab.le t) := by
    rw [hu_val, hv_grad]
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab u₁] with t ht
    rw [ht]; ring
  rw [integral_congr_ae hae_L, integral_congr_ae hae_R,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
    hibp, hu_tr, hv_tr]
  ring

/-- Single-interval fourth-order integration by parts in `W^{m,2}(a, b)` (`4 ≤ m`):
`∫_{a}^{b} u^{(4)} v = ∫_{a}^{b} u'' v'' + [u''' v - u'' v']_a^b`. -/
theorem setIntegral_fourthDeriv_mul_eq_ibp {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 4 ≤ m)
    (u v : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 m) :
    let pt_a : Icc a b := ⟨a, left_mem_Icc.mpr hab.le⟩
    let pt_b : Icc a b := ⟨b, right_mem_Icc.mpr hab.le⟩
    ∫ t in Ioo a b, wkpIntervalDeriv a b m 4 u t * wkpIntervalDeriv a b m 0 v t =
      (∫ t in Ioo a b, wkpIntervalDeriv a b m 2 u t * wkpIntervalDeriv a b m 2 v t) +
      (wkpIntervalTrace hab m 3 u pt_b * wkpIntervalTrace hab m 0 v pt_b -
        wkpIntervalTrace hab m 3 u pt_a * wkpIntervalTrace hab m 0 v pt_a) -
      (wkpIntervalTrace hab m 2 u pt_b * wkpIntervalTrace hab m 1 v pt_b -
        wkpIntervalTrace hab m 2 u pt_a * wkpIntervalTrace hab m 1 v pt_a) := by
  intro pt_a pt_b
  have h1 := wkpInterval_step_ibp hab m 3 0 (by omega) (by omega) u v
  have h2 := wkpInterval_step_ibp hab m 2 1 (by omega) (by omega) u v
  linarith

/-- **Fourth-order broken integration by parts on `BrokenHs hx s` (`s ≥ 4`)**:
for any `u, v ∈ BrokenHs hx s` with `4 ≤ s` on a strict mesh `hx` (`N ≥ 1`), the cellwise sum of
`∫_{I_i} u^{(4)} v` equals the broken Hessian bilinear term `∑_i ∫_{I_i} u'' v''` plus the mesh
skeleton jump-average pairings of `(u''', v)` and `-(u'', v')`. -/
theorem sum_cell_fourthDeriv_mul_eq_bilinear_ibp {N : ℕ} [NeZero N] {a b : ℝ}
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (hs : 4 ≤ s)
    (u v : BrokenHs hx s) :
    (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
      wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 4 (brokenCell hx i u).1 t *
        wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 0 (brokenCell hx i v).1 t) =
      (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
        wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i u).1 t *
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1 t) +
      (∑ n : Fin (N + 1),
        (nodeAvg hx 3 n u * nodeJump hx 0 n v +
          if _ : n.1 = 0 ∨ ¬(n.1 < N) then 0 else nodeAvg hx 0 n v * nodeJump hx 3 n u)) -
      (∑ n : Fin (N + 1),
        (nodeAvg hx 2 n u * nodeJump hx 1 n v +
          if _ : n.1 = 0 ∨ ¬(n.1 < N) then 0 else nodeAvg hx 1 n v * nodeJump hx 2 n u)) := by
  have hm : 4 ≤ ⌊s⌋₊ := Nat.le_floor hs
  have bdry_ident : ∀ (j k : ℕ) (hj : j < ⌊s⌋₊) (hk : k < ⌊s⌋₊),
      (∑ i : Fin N,
        (wkpIntervalTrace (hx.apply_castSucc_lt_succ i) ⌊s⌋₊ j (brokenCell hx i u).1
            ⟨x i.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩ *
          wkpIntervalTrace (hx.apply_castSucc_lt_succ i) ⌊s⌋₊ k (brokenCell hx i v).1
            ⟨x i.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩ -
        wkpIntervalTrace (hx.apply_castSucc_lt_succ i) ⌊s⌋₊ j (brokenCell hx i u).1
            ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩ *
          wkpIntervalTrace (hx.apply_castSucc_lt_succ i) ⌊s⌋₊ k (brokenCell hx i v).1
            ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩)) =
      ∑ n : Fin (N + 1),
        (nodeAvg hx j n u * nodeJump hx k n v +
          if _ : n.1 = 0 ∨ ¬(n.1 < N) then 0 else nodeAvg hx k n v * nodeJump hx j n u) := by
    intro j k hj hk
    let pL : Fin N → ℝ := fun i ↦ brokenCellTrace hx j i u
      ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩
    let pR : Fin N → ℝ := fun i ↦ brokenCellTrace hx j i u
      ⟨x i.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩
    let qL : Fin N → ℝ := fun i ↦ brokenCellTrace hx k i v
      ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩
    let qR : Fin N → ℝ := fun i ↦ brokenCellTrace hx k i v
      ⟨x i.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩
    have hcell_eq : ∀ i : Fin N,
        wkpIntervalTrace (hx.apply_castSucc_lt_succ i) ⌊s⌋₊ j (brokenCell hx i u).1
            ⟨x i.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩ *
          wkpIntervalTrace (hx.apply_castSucc_lt_succ i) ⌊s⌋₊ k (brokenCell hx i v).1
            ⟨x i.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩ -
        wkpIntervalTrace (hx.apply_castSucc_lt_succ i) ⌊s⌋₊ j (brokenCell hx i u).1
            ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩ *
          wkpIntervalTrace (hx.apply_castSucc_lt_succ i) ⌊s⌋₊ k (brokenCell hx i v).1
            ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩ =
        pR i * qR i - pL i * qL i := fun i ↦ by
      dsimp [pL, pR, qL, qR]
      rw [brokenCellTrace_def, brokenCellTrace_def, LinearMap.comp_apply, LinearMap.comp_apply,
        intervalHsTrace_of_lt _ hj, intervalHsTrace_of_lt _ hk]
    simp_rw [hcell_eq]
    rw [sum_cell_boundary_eq_jump_avg pL pR qL qR]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hn0 : n.1 = 0
    · have hn_zero : n = 0 := Fin.ext hn0
      subst hn_zero
      rw [nodeAvg_def, nodeJump_def]
      simp only [Fin.val_zero, ↓reduceDIte, true_or, add_zero, LinearMap.neg_apply,
        brokenTraceRight_apply]
      rfl
    · by_cases hnN : n.1 < N
      · simp only [hn0, hnN, not_true_eq_false, or_false, ↓reduceDIte]
        rw [nodeAvg_def, nodeJump_def, nodeAvg_def, nodeJump_def]
        simp only [hn0, hnN, ↓reduceDIte, LinearMap.smul_apply, LinearMap.add_apply,
          LinearMap.sub_apply, smul_eq_mul, brokenTraceLeft_apply, brokenTraceRight_apply]
        dsimp [pL, pR, qL, qR]; ring
      · have hn_last : n = Fin.last N := Fin.ext (by have := n.2; simp [Fin.val_last]; omega)
        subst hn_last
        simp only [Fin.val_last, (NeZero.pos N).ne', lt_self_iff_false, not_false_eq_true,
          or_true, ↓reduceDIte, add_zero, nodeAvg_last_node, nodeJump_last_node,
          brokenTraceLeft_apply]
        rfl
  have hsum_cells :
      (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
        wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 4 (brokenCell hx i u).1 t *
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 0 (brokenCell hx i v).1 t) =
      (∑ i : Fin N, (∫ t in Ioo (x i.castSucc) (x i.succ),
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i u).1 t *
            wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1 t)) +
      (∑ i : Fin N,
        (wkpIntervalTrace (hx.apply_castSucc_lt_succ i) ⌊s⌋₊ 3 (brokenCell hx i u).1
            ⟨x i.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩ *
          wkpIntervalTrace (hx.apply_castSucc_lt_succ i) ⌊s⌋₊ 0 (brokenCell hx i v).1
            ⟨x i.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩ -
        wkpIntervalTrace (hx.apply_castSucc_lt_succ i) ⌊s⌋₊ 3 (brokenCell hx i u).1
            ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩ *
          wkpIntervalTrace (hx.apply_castSucc_lt_succ i) ⌊s⌋₊ 0 (brokenCell hx i v).1
            ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩)) -
      (∑ i : Fin N,
        (wkpIntervalTrace (hx.apply_castSucc_lt_succ i) ⌊s⌋₊ 2 (brokenCell hx i u).1
            ⟨x i.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩ *
          wkpIntervalTrace (hx.apply_castSucc_lt_succ i) ⌊s⌋₊ 1 (brokenCell hx i v).1
            ⟨x i.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩ -
        wkpIntervalTrace (hx.apply_castSucc_lt_succ i) ⌊s⌋₊ 2 (brokenCell hx i u).1
            ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩ *
          wkpIntervalTrace (hx.apply_castSucc_lt_succ i) ⌊s⌋₊ 1 (brokenCell hx i v).1
            ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact setIntegral_fourthDeriv_mul_eq_ibp (hx.apply_castSucc_lt_succ i) hm
      (brokenCell hx i u).1 (brokenCell hx i v).1
  rw [hsum_cells, bdry_ident 3 0 (by omega) (by omega), bdry_ident 2 1 (by omega) (by omega)]

/-! ### 3. Local Hermite--Taylor Polynomial Approximation on `IntervalHs a b s` (`s > 7/2`) -/

private lemma iterate_derivative_C_mul (c : ℝ) :
    ∀ (n : ℕ) (Q : ℝ[X]), Polynomial.derivative^[n] (Polynomial.C c * Q) =
      Polynomial.C c * (Polynomial.derivative^[n] Q)
  | 0, _ => rfl
  | n + 1, Q => by
      rw [Function.iterate_succ, Function.comp_apply, Polynomial.derivative_C_mul,
        iterate_derivative_C_mul c n]
      rfl

private lemma iterate_derivative_sum {ι : Type*} (S : Finset ι) :
    ∀ (n : ℕ) (F : ι → ℝ[X]), Polynomial.derivative^[n] (∑ m ∈ S, F m) =
      ∑ m ∈ S, Polynomial.derivative^[n] (F m)
  | 0, _ => by simp
  | n + 1, F => by
      rw [Function.iterate_succ, Function.comp_apply, map_sum, iterate_derivative_sum S n]
      rfl

private lemma iterate_derivative_X_sub_C_pow_eval_self (a : ℝ) :
    ∀ (m j : ℕ),
      (Polynomial.derivative^[j] ((Polynomial.X - Polynomial.C a : ℝ[X]) ^ m)).eval a =
        if m = j then (j.factorial : ℝ) else 0
  | m, 0 => by
      rcases m with _ | m'
      · simp
      · simp [pow_succ]
  | 0, j + 1 => by
      rw [pow_zero, Function.iterate_succ, Function.comp_apply, Polynomial.derivative_one]
      have hz : ∀ n : ℕ, Polynomial.derivative^[n] (0 : ℝ[X]) = 0 := fun n ↦ by
        induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ, Function.comp_apply, map_zero, ih]
      simp [hz]
  | m + 1, j + 1 => by
      rw [Function.iterate_succ, Function.comp_apply]
      have hd : Polynomial.derivative ((Polynomial.X - Polynomial.C a : ℝ[X]) ^ (m + 1)) =
          Polynomial.C ((m + 1 : ℕ) : ℝ) * (Polynomial.X - Polynomial.C a) ^ m := by
        rw [Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X,
          Polynomial.derivative_C, sub_zero, mul_one]; rfl
      rw [hd, iterate_derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
        iterate_derivative_X_sub_C_pow_eval_self a m j]
      by_cases hmj : m = j
      · subst hmj; simp [Nat.factorial_succ, mul_comm]
      · simp [hmj]

private lemma wkpIntervalDeriv_ae_eq_trace_add_integral {a b : ℝ} (hab : a < b) {s : ℝ}
    {j : ℕ} (hjl : j + 1 ≤ ⌊s⌋₊) (u : IntervalHs a b s) :
    let pt_a : Icc a b := ⟨a, left_mem_Icc.mpr hab.le⟩
    (wkpIntervalDeriv a b ⌊s⌋₊ j u.1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ intervalHsTrace hab j u pt_a +
        ∫ r in a..t, wkpIntervalDeriv a b ⌊s⌋₊ (j + 1) u.1 r := by
  intro pt_a
  obtain ⟨hval, hgrad, htr⟩ := wkpFirstOrderSlice_props hab ⌊s⌋₊ j hjl u.1
  have hj_lt : j < ⌊s⌋₊ := by omega
  rw [hval, hgrad, intervalHsTrace_of_lt hab hj_lt, htr]
  filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab
      (wkpFirstOrderSlice ⌊s⌋₊ j u.1),
    ae_restrict_mem measurableSet_Ioo] with t ht htI
  rw [ht]
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hab
    (wkpFirstOrderSlice ⌊s⌋₊ j u.1) pt_a (projIcc a b hab.le t)
  have hpt_a : (pt_a : ℝ) = a := rfl
  have hproj_t : ((projIcc a b hab.le t : Icc a b) : ℝ) = t := by
    rw [projIcc_of_mem hab.le (Ioo_subset_Icc_self htI)]
  rw [hpt_a, hproj_t] at hftc
  linarith

private lemma primitive_sq_le_sub_mul_integral_sq {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioo a b))) {t : ℝ} (hta_le : a ≤ t) (htb_le : t ≤ b) :
    (∫ r in a..t, g r) ^ 2 ≤ (b - a) * ∫ r in Ioo a b, (g r) ^ 2 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rcases eq_or_lt_of_le hta_le with rfl | hta_lt
  · rw [intervalIntegral.integral_same, sq, zero_mul]
    exact mul_nonneg hba.le (integral_nonneg fun _ ↦ sq_nonneg _)
  · have hsub : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo le_rfl htb_le
    have : IsFiniteMeasure (volume.restrict ((⟨Ioo a t, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
      Real.isFiniteMeasure_restrict_Ioo a t
    have hgt : MemLp g 2 (volume.restrict (Ioo a t)) :=
      hg.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hl1 := Lp.integral_norm_le_mul_norm (hgt.toLp g)
    simp only [Measure.restrict_apply_univ] at hl1
    have hta : 0 < t - a := sub_pos.mpr hta_lt
    rw [Real.volume_Ioo, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hta.le,
      ENNReal.toReal_ofNat, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring] at hl1
    have hint_eq : ∫ x in Ioo a t, ‖(hgt.toLp g : ℝ → ℝ) x‖ = ∫ x in Ioo a t, ‖g x‖ :=
      integral_congr_ae (hgt.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hint_eq] at hl1
    have habs : |∫ r in a..t, g r| ≤ (t - a) ^ (1 / 2 : ℝ) * ‖hgt.toLp g‖ := by
      calc |∫ r in a..t, g r| = ‖∫ r in a..t, g r‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ r in a..t, ‖g r‖ := intervalIntegral.norm_integral_le_integral_norm hta_lt.le
        _ = ∫ r in Ioo a t, ‖g r‖ := by
            rw [intervalIntegral.integral_of_le hta_lt.le, integral_Ioc_eq_integral_Ioo]
        _ ≤ (t - a) ^ (1 / 2 : ℝ) * ‖hgt.toLp g‖ := hl1
    have hsq1 : (∫ r in a..t, g r) ^ 2 ≤ (t - a) * ‖hgt.toLp g‖ ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs, mul_pow, ← Real.rpow_natCast ((t - a) ^ (1 / 2 : ℝ)) 2, Nat.cast_ofNat,
        ← Real.rpow_mul hta.le, show (1 / 2 : ℝ) * 2 = 1 by ring, Real.rpow_one] at h
      exact h
    have hnsq : ‖hgt.toLp g‖ ^ 2 = ∫ r in Ioo a t, (g r) ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using MemLp.norm_toLp_sq hgt
    have hmono : ∫ r in Ioo a t, (g r) ^ 2 ≤ ∫ r in Ioo a b, (g r) ^ 2 :=
      setIntegral_mono_set hg.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _) hsub.eventuallySubset
    calc (∫ r in a..t, g r) ^ 2
        ≤ (t - a) * ∫ r in Ioo a t, (g r) ^ 2 := by rwa [hnsq] at hsq1
      _ ≤ (b - a) * ∫ r in Ioo a b, (g r) ^ 2 :=
          mul_le_mul (by linarith) hmono (integral_nonneg fun _ ↦ sq_nonneg _) hba.le

private lemma setIntegral_sq_primitive_from_left_le {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioo a b))) :
    ∫ t in Ioo a b, (∫ r in a..t, g r) ^ 2 ≤ (b - a) ^ 2 * ∫ r in Ioo a b, (g r) ^ 2 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have : IsFiniteMeasure (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
    Real.isFiniteMeasure_restrict_Ioo a b
  have hG_cont : ContinuousOn (fun t ↦ ∫ r in a..t, g r) (Icc a b) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
      (hg.integrable one_le_two) (left_mem_Icc.mpr hab.le)
  have hG_sq_int : IntegrableOn (fun t ↦ (∫ r in a..t, g r) ^ 2) (Ioo a b) volume :=
    ((continuous_pow 2).comp_continuousOn hG_cont).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  calc ∫ t in Ioo a b, (∫ r in a..t, g r) ^ 2
      ≤ ∫ _ in Ioo a b, ((b - a) * ∫ r in Ioo a b, (g r) ^ 2) :=
        setIntegral_mono_on hG_sq_int (integrableOn_const (by simp)) measurableSet_Ioo
          fun _ ht ↦ primitive_sq_le_sub_mul_integral_sq hab hg ht.1.le ht.2.le
    _ = (b - a) ^ 2 * ∫ r in Ioo a b, (g r) ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal hba.le]
        ring

private lemma setIntegral_sub_left_sq_le_slobodeckij {a b σ : ℝ} (hab : a < b)
    (hσ : 1 / 2 < σ) {w : C(Icc a b, ℝ)} {g : ℝ → ℝ}
    (hholder : ∀ x y : Icc a b, |w x - w y| ≤
      fractionalMorreyConst1D σ * Real.sqrt (FiniteElement.slobodeckijEnergy1D σ a b g).toReal *
        |x.1 - y.1| ^ (σ - 1 / 2)) :
    let pt_a : Icc a b := ⟨a, left_mem_Icc.mpr hab.le⟩
    ∫ t in Ioo a b, (w (projIcc a b hab.le t) - w pt_a) ^ 2 ≤
      fractionalMorreyConst1D σ ^ 2 * (b - a) ^ (2 * σ) *
        (FiniteElement.slobodeckijEnergy1D σ a b g).toReal := by
  intro pt_a
  have hba : 0 < b - a := sub_pos.mpr hab
  have hα : 0 < σ - 1 / 2 := by linarith
  set C := fractionalMorreyConst1D σ
  set E := (FiniteElement.slobodeckijEnergy1D σ a b g).toReal
  have hC_pos : 0 < C := fractionalMorreyConst1D_pos hσ
  have hpt : ∀ t ∈ Ioo a b, (w (projIcc a b hab.le t) - w pt_a) ^ 2 ≤
      C ^ 2 * (b - a) ^ (2 * σ - 1) * E := by
    intro t ht
    have h1 := hholder (projIcc a b hab.le t) pt_a
    have hproj : ((projIcc a b hab.le t : Icc a b) : ℝ) = t := by
      rw [projIcc_of_mem hab.le (Ioo_subset_Icc_self ht)]
    have hpta : (pt_a : ℝ) = a := rfl
    rw [hproj, hpta, abs_of_pos (sub_pos.mpr ht.1)] at h1
    have hrpow : (t - a) ^ (σ - 1 / 2) ≤ (b - a) ^ (σ - 1 / 2) :=
      Real.rpow_le_rpow (sub_pos.mpr ht.1).le (by linarith [ht.2]) hα.le
    have h2 : |w (projIcc a b hab.le t) - w pt_a| ≤
        C * Real.sqrt E * (b - a) ^ (σ - 1 / 2) :=
      h1.trans (mul_le_mul_of_nonneg_left hrpow (by positivity))
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg,
      ← Real.rpow_natCast ((b - a) ^ (σ - 1 / 2)) 2, Nat.cast_ofNat,
      ← Real.rpow_mul hba.le, show (σ - 1 / 2) * 2 = 2 * σ - 1 by ring] at hsq
    linarith
  have hcont : ContinuousOn (fun t ↦ (w (projIcc a b hab.le t) - w pt_a) ^ 2) (Icc a b) :=
    ((continuous_pow 2).comp ((w.continuous.comp continuous_projIcc).sub
      continuous_const)).continuousOn
  calc ∫ t in Ioo a b, (w (projIcc a b hab.le t) - w pt_a) ^ 2
      ≤ ∫ _ in Ioo a b, (C ^ 2 * (b - a) ^ (2 * σ - 1) * E) :=
        setIntegral_mono_on (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
          (integrableOn_const (by simp)) measurableSet_Ioo hpt
    _ = C ^ 2 * (b - a) ^ (2 * σ) * E := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal hba.le]
        have hr : (b - a) * (b - a) ^ (2 * σ - 1) = (b - a) ^ (2 * σ) := by
          have := (Real.rpow_add hba 1 (2 * σ - 1)).symm
          rw [Real.rpow_one] at this
          exact this.trans (congrArg _ (by ring))
        calc (b - a) * (C ^ 2 * (b - a) ^ (2 * σ - 1) * E)
            = C ^ 2 * ((b - a) * (b - a) ^ (2 * σ - 1)) * E := by ring
          _ = C ^ 2 * (b - a) ^ (2 * σ) * E := by rw [hr]

private lemma setIntegral_sub_average_sq_le_slobodeckij {a b σ : ℝ} (hab : a < b)
    (hσ : 0 < σ) {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Ioo a b)))
    (hE : FiniteElement.slobodeckijEnergy1D σ a b g < ⊤) :
    ∫ t in Ioo a b, (g t - ⨍ y in Ioo a b, g y) ^ 2 ≤
      (b - a) ^ (2 * σ) * (FiniteElement.slobodeckijEnergy1D σ a b g).toReal := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have : IsFiniteMeasure (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
    Real.isFiniteMeasure_restrict_Ioo a b
  have hg_int : IntegrableOn g (Ioo a b) volume := hg.integrable one_le_two
  set avg := ⨍ y in Ioo a b, g y
  have havg_eq : (b - a) * avg = ∫ y in Ioo a b, g y := by
    dsimp [avg]
    rw [MeasureTheory.setAverage_eq, smul_eq_mul, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal hba.le]
    field_simp [hba.ne']
  have hdiff_memLp : ∀ t : ℝ, MemLp (fun y ↦ g t - g y) 2 (volume.restrict (Ioo a b)) :=
    fun t ↦ (memLp_const (g t)).sub hg
  have hpt_double : ∀ t : ℝ,
      (g t - avg) ^ 2 ≤ (b - a)⁻¹ * ∫ y in Ioo a b, (g t - g y) ^ 2 := fun t ↦ by
    have hid : ∫ y in Ioo a b, (g t - g y) = (b - a) * (g t - avg) := by
      rw [integral_sub (integrableOn_const (by simp)) hg_int, setIntegral_const, smul_eq_mul,
        Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hba.le, ← havg_eq]
      ring
    let gtLp := (hdiff_memLp t).toLp (fun y ↦ g t - g y)
    have hl1 := Lp.integral_norm_le_mul_norm gtLp
    simp only [Measure.restrict_apply_univ] at hl1
    rw [Real.volume_Ioo, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hba.le,
      ENNReal.toReal_ofNat, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring] at hl1
    have hl1_eq : ∫ y in Ioo a b, ‖(gtLp : ℝ → ℝ) y‖ = ∫ y in Ioo a b, |g t - g y| :=
      integral_congr_ae ((hdiff_memLp t).coeFn_toLp.mono fun y hy ↦ by
        dsimp only [gtLp]; rw [hy, Real.norm_eq_abs])
    rw [hl1_eq] at hl1
    have habs : (b - a) * |g t - avg| ≤ (b - a) ^ (1 / 2 : ℝ) * ‖gtLp‖ := by
      calc (b - a) * |g t - avg| = |∫ y in Ioo a b, (g t - g y)| := by
            rw [hid, abs_mul, abs_of_pos hba]
        _ = ‖∫ y in Ioo a b, (g t - g y)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ y in Ioo a b, ‖g t - g y‖ := norm_integral_le_integral_norm _
        _ = ∫ y in Ioo a b, |g t - g y| := by simp_rw [Real.norm_eq_abs]
        _ ≤ (b - a) ^ (1 / 2 : ℝ) * ‖gtLp‖ := hl1
    have hsq := pow_le_pow_left₀ (by positivity) habs 2
    rw [mul_pow, sq_abs, mul_pow, ← Real.rpow_natCast ((b - a) ^ (1 / 2 : ℝ)) 2,
      Nat.cast_ofNat, ← Real.rpow_mul hba.le, show (1 / 2 : ℝ) * 2 = 1 by ring,
      Real.rpow_one] at hsq
    have hnsq : ‖gtLp‖ ^ 2 = ∫ y in Ioo a b, (g t - g y) ^ 2 := by
      have h := MemLp.norm_toLp_sq (hdiff_memLp t)
      simp only [Real.norm_eq_abs, sq_abs] at h
      exact h
    rw [hnsq] at hsq
    have hdiv := mul_le_mul_of_nonneg_left hsq (inv_pos.mpr (pow_pos hba 2)).le
    have hL : ((b - a) ^ 2)⁻¹ * ((b - a) ^ 2 * (g t - avg) ^ 2) = (g t - avg) ^ 2 := by
      field_simp [hba.ne']
    have hR : ((b - a) ^ 2)⁻¹ * ((b - a) * ∫ y in Ioo a b, (g t - g y) ^ 2) =
        (b - a)⁻¹ * ∫ y in Ioo a b, (g t - g y) ^ 2 := by
      field_simp [hba.ne']
    linarith
  have hker_dom : ∀ t ∈ Ioo a b, ∀ y ∈ Ioo a b,
      ENNReal.ofReal ((g t - g y) ^ 2) ≤
        ENNReal.ofReal ((b - a) ^ (1 + 2 * σ)) *
          (‖g t - g y‖ₑ ^ 2 / ENNReal.ofReal (|t - y| ^ (1 + 2 * σ))) := by
    intro t ht y hy
    by_cases hty : t = y
    · subst hty; simp
    · have hpos_ty : 0 < |t - y| := abs_pos.mpr (sub_ne_zero.mpr hty)
      have hle_ty : |t - y| ≤ b - a :=
        abs_le.mpr ⟨by linarith [ht.1, hy.2], by linarith [hy.1, ht.2]⟩
      have hrpow_pos : 0 < |t - y| ^ (1 + 2 * σ) := Real.rpow_pos_of_pos hpos_ty _
      have hrpow_le : |t - y| ^ (1 + 2 * σ) ≤ (b - a) ^ (1 + 2 * σ) :=
        Real.rpow_le_rpow hpos_ty.le hle_ty (by linarith)
      have hnum : ENNReal.ofReal ((g t - g y) ^ 2) = ‖g t - g y‖ₑ ^ 2 := by
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      rw [hnum, ENNReal.div_eq_inv_mul, ← mul_assoc]
      conv_lhs => rw [← one_mul (‖g t - g y‖ₑ ^ 2)]
      gcongr
      have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal (|t - y| ^ (1 + 2 * σ)) *
          (ENNReal.ofReal (|t - y| ^ (1 + 2 * σ)))⁻¹ :=
        (ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hrpow_pos).ne'
          ENNReal.ofReal_ne_top).symm
      rw [h1]; gcongr
  have hsub_memLp : MemLp (fun t ↦ g t - avg) 2 (volume.restrict (Ioo a b)) :=
    hg.sub (memLp_const avg)
  have hlintegral_le :
      ∫⁻ t in Ioo a b, ENNReal.ofReal ((g t - avg) ^ 2) ≤
        ENNReal.ofReal ((b - a) ^ (2 * σ)) * FiniteElement.slobodeckijEnergy1D σ a b g := by
    have hstep1 : ∀ t ∈ Ioo a b,
        ENNReal.ofReal ((g t - avg) ^ 2) ≤
          ENNReal.ofReal ((b - a)⁻¹) * ∫⁻ y in Ioo a b, ENNReal.ofReal ((g t - g y) ^ 2) := by
      intro t _
      have hint_sq := (hdiff_memLp t).integrable_sq
      rw [← ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun _ ↦ sq_nonneg _),
        ← ENNReal.ofReal_mul (inv_pos.mpr hba).le]
      exact ENNReal.ofReal_le_ofReal (hpt_double t)
    have hstep2 : ∀ t ∈ Ioo a b,
        ∫⁻ y in Ioo a b, ENNReal.ofReal ((g t - g y) ^ 2) ≤
          ENNReal.ofReal ((b - a) ^ (1 + 2 * σ)) *
            ∫⁻ y in Ioo a b, ‖g t - g y‖ₑ ^ 2 / ENNReal.ofReal (|t - y| ^ (1 + 2 * σ)) := by
      intro t ht
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact setLIntegral_mono' measurableSet_Ioo fun y hy ↦ hker_dom t ht y hy
    calc ∫⁻ t in Ioo a b, ENNReal.ofReal ((g t - avg) ^ 2)
        ≤ ∫⁻ t in Ioo a b, ENNReal.ofReal ((b - a)⁻¹) *
            (ENNReal.ofReal ((b - a) ^ (1 + 2 * σ)) *
              ∫⁻ y in Ioo a b, ‖g t - g y‖ₑ ^ 2 / ENNReal.ofReal (|t - y| ^ (1 + 2 * σ))) :=
          setLIntegral_mono' measurableSet_Ioo fun t ht ↦
            (hstep1 t ht).trans (by gcongr; exact hstep2 t ht)
      _ = ENNReal.ofReal ((b - a)⁻¹ * (b - a) ^ (1 + 2 * σ)) *
            FiniteElement.slobodeckijEnergy1D σ a b g := by
          simp_rw [← mul_assoc]
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
              ENNReal.ofReal_ne_top),
            ENNReal.ofReal_mul (inv_pos.mpr hba).le, FiniteElement.slobodeckijEnergy1D_def]
      _ = ENNReal.ofReal ((b - a) ^ (2 * σ)) * FiniteElement.slobodeckijEnergy1D σ a b g := by
          congr 2
          rw [show (1 : ℝ) + 2 * σ = 1 + (2 * σ) by ring, Real.rpow_add hba, Real.rpow_one,
            inv_mul_cancel_left₀ hba.ne']
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
    hsub_memLp.integrable_sq.aestronglyMeasurable]
  have hfin_rhs : ENNReal.ofReal ((b - a) ^ (2 * σ)) *
      FiniteElement.slobodeckijEnergy1D σ a b g ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE.ne
  exact (ENNReal.toReal_mono hfin_rhs hlintegral_le).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)])

/-- Truncated Taylor polynomial with a specified endpoint coefficient at the top order `M`:
agrees with `intervalTaylorPoly` when `c = intervalHsTrace hab M u pt_a`, and allows setting
`c` to the cell average `⨍ y in Ioo a b, u^{(⌊s⌋₊)} y` when `M = ⌊s⌋₊` and `0 < fract s ≤ 1/2`. -/
private noncomputable def modifiedTaylorPoly {a b : ℝ} (hab : a < b) {s : ℝ}
    (M : ℕ) (c_top : ℝ) (u : IntervalHs a b s) : ℝ[X] :=
  let pt_a : Icc a b := ⟨a, left_mem_Icc.mpr hab.le⟩
  (∑ m ∈ Finset.range M,
    Polynomial.C (intervalHsTrace hab m u pt_a / (m.factorial : ℝ)) *
      (Polynomial.X - Polynomial.C a) ^ m) +
    Polynomial.C (c_top / (M.factorial : ℝ)) * (Polynomial.X - Polynomial.C a) ^ M

private lemma modifiedTaylorPoly_mem_degreeLE {a b : ℝ} (hab : a < b) {s : ℝ}
    {M k : ℕ} (hMk : M ≤ k) (c_top : ℝ) (u : IntervalHs a b s) :
    modifiedTaylorPoly hab M c_top u ∈ Polynomial.degreeLE ℝ k := by
  rw [Polynomial.mem_degreeLE]
  unfold modifiedTaylorPoly; dsimp only
  have hterm : ∀ (m : ℕ) (_ : m ≤ k) (val : ℝ),
      (Polynomial.C val * (Polynomial.X - Polynomial.C a) ^ m).degree ≤ (k : WithBot ℕ) :=
    fun m hm val ↦ by
      refine (Polynomial.degree_mul_le _ _).trans ?_
      have hdC := Polynomial.degree_C_le (a := val)
      have hdX : ((Polynomial.X - Polynomial.C a : ℝ[X]) ^ m).degree ≤ (m : WithBot ℕ) := by
        rw [Polynomial.degree_pow, Polynomial.degree_X_sub_C, nsmul_eq_mul, mul_one]
      exact (add_le_add hdC hdX).trans (by simp [hm])
  refine (Polynomial.degree_add_le _ _).trans (max_le ?_ (hterm M hMk _))
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun m hm ↦ ?_)
  exact hterm m ((Finset.mem_range.mp hm).le.trans hMk) _

private lemma modifiedTaylorPoly_iteratedDeriv_eval_left {a b : ℝ} (hab : a < b) {s : ℝ}
    (M : ℕ) (c_top : ℝ) (u : IntervalHs a b s) {j : ℕ} (hj : j ≤ M) :
    (Polynomial.derivative^[j] (modifiedTaylorPoly hab M c_top u)).eval a =
      if j < M then intervalHsTrace hab j u ⟨a, left_mem_Icc.mpr hab.le⟩ else c_top := by
  let pt_a : Icc a b := ⟨a, left_mem_Icc.mpr hab.le⟩
  have hadd_iter : ∀ (n : ℕ) (P Q : ℝ[X]),
      Polynomial.derivative^[n] (P + Q) =
        Polynomial.derivative^[n] P + Polynomial.derivative^[n] Q := fun n P Q ↦ by
    induction n generalizing P Q with
    | zero => rfl
    | succ n ih =>
        rw [Function.iterate_succ, Function.comp_apply, map_add, ih]
        rfl
  change (Polynomial.derivative^[j]
    ((∑ m ∈ Finset.range M,
      Polynomial.C (intervalHsTrace hab m u pt_a / (m.factorial : ℝ)) *
        (Polynomial.X - Polynomial.C a) ^ m) +
      Polynomial.C (c_top / (M.factorial : ℝ)) * (Polynomial.X - Polynomial.C a) ^ M)).eval a = _
  rw [hadd_iter, Polynomial.eval_add, iterate_derivative_sum, ← Polynomial.coe_evalRingHom,
    map_sum, Polynomial.coe_evalRingHom, iterate_derivative_C_mul, Polynomial.eval_mul,
    Polynomial.eval_C, iterate_derivative_X_sub_C_pow_eval_self]
  by_cases hjM : j < M
  · have hne : M ≠ j := by omega
    simp only [hjM, hne, ↓reduceIte, mul_zero, add_zero]
    rw [Finset.sum_eq_single j]
    · rw [iterate_derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
        iterate_derivative_X_sub_C_pow_eval_self]
      simp only [↓reduceIte]
      exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
    · intro m _ hmj
      rw [iterate_derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
        iterate_derivative_X_sub_C_pow_eval_self]
      simp [hmj]
    · intro hj_not; exfalso; exact hj_not (Finset.mem_range.mpr hjM)
  · have hjeq : j = M := by omega
    subst hjeq
    simp only [lt_irrefl, ↓reduceIte]
    rw [Finset.sum_eq_zero, zero_add]
    · exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
    · intro m hm
      have hmj : m ≠ j := (Finset.mem_range.mp hm).ne
      rw [iterate_derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
        iterate_derivative_X_sub_C_pow_eval_self]
      simp [hmj]

private lemma modifiedTaylorPoly_iteratedDeriv_gt_eq_zero {a b : ℝ} (hab : a < b) {s : ℝ}
    (M : ℕ) (c_top : ℝ) (u : IntervalHs a b s) {j : ℕ} (hj : M < j) :
    Polynomial.derivative^[j] (modifiedTaylorPoly hab M c_top u) = 0 := by
  have hdeg : (modifiedTaylorPoly hab M c_top u).natDegree ≤ M :=
    Polynomial.natDegree_le_of_degree_le
      (Polynomial.mem_degreeLE.mp (modifiedTaylorPoly_mem_degreeLE hab le_rfl c_top u))
  exact Polynomial.iterate_derivative_eq_zero (hdeg.trans_lt hj)

private lemma modifiedTaylorPoly_iteratedDeriv_self_eval {a b : ℝ} (hab : a < b) {s : ℝ}
    (M : ℕ) (c_top : ℝ) (u : IntervalHs a b s) (t : ℝ) :
    (Polynomial.derivative^[M] (modifiedTaylorPoly hab M c_top u)).eval t = c_top := by
  set Q := modifiedTaylorPoly hab M c_top u
  have hdeg_dQ : (Polynomial.derivative^[M] Q).natDegree = 0 := by
    rw [← Polynomial.derivative_eq_zero]
    rw [← Function.comp_apply (f := Polynomial.derivative), ← Function.iterate_succ']
    exact modifiedTaylorPoly_iteratedDeriv_gt_eq_zero hab M c_top u (Nat.lt_succ_self M)
  have h_at_a := modifiedTaylorPoly_iteratedDeriv_eval_left hab M c_top u le_rfl
  simp only [lt_irrefl, ↓reduceIte] at h_at_a
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg_dQ] at h_at_a ⊢
  simpa using h_at_a

/-- Top-level `L²` residual bound for `modifiedTaylorPoly`: choosing `(M, c_top)` according to
whether `k + 1 ≤ ⌊s⌋₊` or `⌊s⌋₊ ≤ k` (and whether `fract s = 0`, `0 < fract s ≤ 1/2`, or
`1/2 < fract s`), there exists `3 ≤ M_top ≤ ⌊s⌋₊` such that the `M_top`-th derivative error in
`L²(a, b)` is bounded by `C_top * (b - a)^{2(μ - M_top)} * intervalHsNormSq u` and all lower
traces `j < M_top` match at `a`. -/
private lemma exists_top_taylor_residual_sq_le (k : ℕ) {s : ℝ} (hs : 7 / 2 < s) (hk : 3 ≤ k) :
    let μ := min ((k : ℝ) + 1) s
    ∃ (M_top : ℕ) (C_top : ℝ), 3 ≤ M_top ∧ M_top ≤ ⌊s⌋₊ ∧ (M_top : ℝ) ≤ μ ∧ 0 < C_top ∧
      ∀ {a b : ℝ} (hab : a < b) (u : IntervalHs a b s),
        ∃ Q ∈ Polynomial.degreeLE ℝ k,
          (∀ j < M_top, (Polynomial.derivative^[j] Q).eval a =
            intervalHsTrace hab j u ⟨a, left_mem_Icc.mpr hab.le⟩) ∧
          (∀ j, M_top < j → Polynomial.derivative^[j] Q = 0) ∧
          (3 < M_top ∨ (M_top = 3 ∧ ⌊s⌋₊ = 3 ∧ 1 / 2 < Int.fract s ∧
            (Polynomial.derivative^[3] Q).eval a =
              intervalHsTrace hab 3 u ⟨a, left_mem_Icc.mpr hab.le⟩)) ∧
          ∫ t in Ioo a b,
            (wkpIntervalDeriv a b ⌊s⌋₊ M_top u.1 t -
              (Polynomial.derivative^[M_top] Q).eval t) ^ 2 ≤
            C_top * (b - a) ^ (2 * (μ - (M_top : ℝ))) * intervalHsNormSq u := by
  intro μ
  have hs0 : 0 ≤ s := by linarith
  have hs_decomp : (⌊s⌋₊ : ℝ) + Int.fract s = s := by
    have hfl := Int.floor_add_fract s
    have hnat : (⌊s⌋ : ℝ) = (⌊s⌋₊ : ℝ) := by
      exact_mod_cast (Int.natCast_floor_eq_floor hs0).symm
    linarith
  have hfr_nn : 0 ≤ Int.fract s := Int.fract_nonneg s
  have hfr_lt : Int.fract s < 1 := Int.fract_lt_one s
  have hfl3 : 3 ≤ ⌊s⌋₊ := by
    have : (5 / 2 : ℝ) < (⌊s⌋₊ : ℝ) := by linarith
    by_contra hlt; push Not at hlt
    have : (⌊s⌋₊ : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ hlt
    linarith
  by_cases hk_le : k + 1 ≤ ⌊s⌋₊
  · have hμ_eq : μ = (k : ℝ) + 1 := min_eq_left (by
      have : ((k + 1 : ℕ) : ℝ) ≤ (⌊s⌋₊ : ℝ) := by exact_mod_cast hk_le
      push_cast at this; linarith)
    refine ⟨k + 1, 1, by omega, hk_le, by rw [hμ_eq]; push_cast; rfl, one_pos,
      fun {a b} hab u ↦ ?_⟩
    let pt_a : Icc a b := ⟨a, left_mem_Icc.mpr hab.le⟩
    let Q := modifiedTaylorPoly hab k (intervalHsTrace hab k u pt_a) u
    refine ⟨Q, modifiedTaylorPoly_mem_degreeLE hab le_rfl _ u, ?_, ?_, Or.inl (by omega), ?_⟩
    · intro j hj
      rw [modifiedTaylorPoly_iteratedDeriv_eval_left hab k _ u (by omega)]
      split_ifs with hlt
      · rfl
      · have : j = k := by omega
        subst this; rfl
    · intro j hj
      exact modifiedTaylorPoly_iteratedDeriv_gt_eq_zero hab k _ u (by omega)
    · have hQ_zero : Polynomial.derivative^[k + 1] Q = 0 :=
        modifiedTaylorPoly_iteratedDeriv_gt_eq_zero hab k _ u (Nat.lt_succ_self k)
      rw [hQ_zero, hμ_eq, Nat.cast_add, Nat.cast_one, sub_self, mul_zero,
        Real.rpow_zero, one_mul, one_mul]
      simp_rw [Polynomial.eval_zero, sub_zero]
      have hnorm_sq : ∫ t in Ioo a b, (wkpIntervalDeriv a b ⌊s⌋₊ (k + 1) u.1 t) ^ 2 =
          ‖wkpIntervalDeriv a b ⌊s⌋₊ (k + 1) u.1‖ ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs] using
          Lp.integral_norm_sq_eq_norm_sq (wkpIntervalDeriv a b ⌊s⌋₊ (k + 1) u.1)
      have hterm_le : ‖wkpIntervalDeriv a b ⌊s⌋₊ (k + 1) u.1‖ ^ 2 ≤ ‖u.1‖ ^ 2 := by
        rw [norm_sq_wkp_eq_sum_wkpIntervalDeriv a b ⌊s⌋₊ u.1]
        exact Finset.single_le_sum
          (f := fun j ↦ ‖wkpIntervalDeriv a b ⌊s⌋₊ j u.1‖ ^ 2)
          (fun j _ ↦ sq_nonneg _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le))
      have hEnn : 0 ≤ (FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
          (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u.1)).toReal := ENNReal.toReal_nonneg
      rw [hnorm_sq, intervalHsNormSq_def]
      split_ifs <;> linarith
  · push Not at hk_le
    have hfl_le_k : ⌊s⌋₊ ≤ k := by omega
    have hμ_eq : μ = s := min_eq_right (by
      have : (⌊s⌋₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hfl_le_k
      linarith)
    by_cases hfr0 : Int.fract s = 0
    · have hs_eq_fl : s = (⌊s⌋₊ : ℝ) := by linarith
      have hfl4 : 4 ≤ ⌊s⌋₊ := by
        by_contra hlt; push Not at hlt
        have : (⌊s⌋₊ : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ hlt
        linarith
      refine ⟨⌊s⌋₊, 1, by omega, le_rfl, by linarith, one_pos, fun {a b} hab u ↦ ?_⟩
      let pt_a : Icc a b := ⟨a, left_mem_Icc.mpr hab.le⟩
      let Q := modifiedTaylorPoly hab (⌊s⌋₊ - 1) (intervalHsTrace hab (⌊s⌋₊ - 1) u pt_a) u
      refine ⟨Q, modifiedTaylorPoly_mem_degreeLE hab (by omega) _ u, ?_, ?_, Or.inl (by omega), ?_⟩
      · intro j hj
        rw [modifiedTaylorPoly_iteratedDeriv_eval_left hab (⌊s⌋₊ - 1) _ u (by omega)]
        split_ifs with hlt
        · rfl
        · have : j = ⌊s⌋₊ - 1 := by omega
          subst this; rfl
      · intro j hj
        exact modifiedTaylorPoly_iteratedDeriv_gt_eq_zero hab (⌊s⌋₊ - 1) _ u (by omega)
      · have hQ_zero : Polynomial.derivative^[⌊s⌋₊] Q = 0 :=
          modifiedTaylorPoly_iteratedDeriv_gt_eq_zero hab (⌊s⌋₊ - 1) _ u (by omega)
        have hexp0 : μ - (⌊s⌋₊ : ℝ) = 0 := by linarith
        rw [hQ_zero, hexp0, mul_zero, Real.rpow_zero, one_mul, one_mul]
        simp_rw [Polynomial.eval_zero, sub_zero]
        have hnorm_sq : ∫ t in Ioo a b, (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u.1 t) ^ 2 =
            ‖wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u.1‖ ^ 2 := by
          simpa [Real.norm_eq_abs, sq_abs] using
            Lp.integral_norm_sq_eq_norm_sq (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u.1)
        have hterm_le : ‖wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u.1‖ ^ 2 ≤ ‖u.1‖ ^ 2 := by
          rw [norm_sq_wkp_eq_sum_wkpIntervalDeriv a b ⌊s⌋₊ u.1]
          exact Finset.single_le_sum
            (f := fun j ↦ ‖wkpIntervalDeriv a b ⌊s⌋₊ j u.1‖ ^ 2)
            (fun j _ ↦ sq_nonneg _)
            (Finset.mem_range.mpr (Nat.lt_succ_self ⌊s⌋₊))
        have hEnn : 0 ≤ (FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
            (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u.1)).toReal := ENNReal.toReal_nonneg
        rw [hnorm_sq, intervalHsNormSq_def]
        simp only [hfr0, ↓reduceIte, add_zero]
        exact hterm_le
    · have hfr_pos : 0 < Int.fract s := lt_of_le_of_ne hfr_nn (Ne.symm hfr0)
      by_cases hfr_half : 1 / 2 < Int.fract s
      · set C_m := fractionalMorreyConst1D (Int.fract s) ^ 2
        have hCm_pos : 0 < C_m := pow_pos (fractionalMorreyConst1D_pos hfr_half) 2
        refine ⟨⌊s⌋₊, C_m, hfl3, le_rfl, by rw [hμ_eq]; linarith, hCm_pos,
          fun {a b} hab u ↦ ?_⟩
        let pt_a : Icc a b := ⟨a, left_mem_Icc.mpr hab.le⟩
        let c_top := intervalHsTrace hab ⌊s⌋₊ u pt_a
        let Q := modifiedTaylorPoly hab ⌊s⌋₊ c_top u
        have hQM_const : ∀ t, (Polynomial.derivative^[⌊s⌋₊] Q).eval t = c_top :=
          modifiedTaylorPoly_iteratedDeriv_self_eval hab ⌊s⌋₊ c_top u
        refine ⟨Q, modifiedTaylorPoly_mem_degreeLE hab hfl_le_k _ u, ?_, ?_, ?_, ?_⟩
        · intro j hj
          rw [modifiedTaylorPoly_iteratedDeriv_eval_left hab ⌊s⌋₊ _ u hj.le]
          simp [hj]
        · intro j hj
          exact modifiedTaylorPoly_iteratedDeriv_gt_eq_zero hab ⌊s⌋₊ _ u hj
        · by_cases hgt3 : 3 < ⌊s⌋₊
          · exact Or.inl hgt3
          · have heq3 : ⌊s⌋₊ = 3 := by omega
            refine Or.inr ⟨heq3, heq3, hfr_half, ?_⟩
            simpa [heq3, c_top] using hQM_const a
        · have hae_tr := wkpIntervalDeriv_ae_eq_intervalHsTrace hab hs0
            (by linarith : (⌊s⌋₊ : ℝ) + 1 / 2 < s) u
          have hint_eq : ∫ t in Ioo a b,
              (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u.1 t -
                (Polynomial.derivative^[⌊s⌋₊] Q).eval t) ^ 2 =
              ∫ t in Ioo a b,
                (intervalHsTrace hab ⌊s⌋₊ u (projIcc a b hab.le t) - c_top) ^ 2 := by
            refine integral_congr_ae (hae_tr.mono fun t ht ↦ ?_)
            dsimp only; rw [ht, hQM_const]
          rw [hint_eq]
          have hbd := setIntegral_sub_left_sq_le_slobodeckij hab hfr_half
            (intervalHsTrace_holder_bound hab hfr_half u).1
          have hexp : μ - (⌊s⌋₊ : ℝ) = Int.fract s := by rw [hμ_eq]; linarith
          have hE_le : (FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
              (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u.1)).toReal ≤ intervalHsNormSq u := by
            rw [intervalHsNormSq_def]
            simp only [hfr0, ↓reduceIte]
            linarith [sq_nonneg ‖u.1‖]
          rw [hexp]
          exact hbd.trans (mul_le_mul_of_nonneg_left hE_le (by positivity))
      · push Not at hfr_half
        have hfl4 : 4 ≤ ⌊s⌋₊ := by
          by_contra hlt; push Not at hlt
          have : (⌊s⌋₊ : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ hlt
          linarith
        refine ⟨⌊s⌋₊, 1, by omega, le_rfl, by rw [hμ_eq]; linarith, one_pos,
          fun {a b} hab u ↦ ?_⟩
        let g : ℝ → ℝ := wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u.1
        let c_top := ⨍ y in Ioo a b, g y
        let Q := modifiedTaylorPoly hab ⌊s⌋₊ c_top u
        have hQM_const : ∀ t, (Polynomial.derivative^[⌊s⌋₊] Q).eval t = c_top :=
          modifiedTaylorPoly_iteratedDeriv_self_eval hab ⌊s⌋₊ c_top u
        refine ⟨Q, modifiedTaylorPoly_mem_degreeLE hab hfl_le_k _ u, ?_, ?_,
          Or.inl (by omega), ?_⟩
        · intro j hj
          rw [modifiedTaylorPoly_iteratedDeriv_eval_left hab ⌊s⌋₊ _ u hj.le]
          simp [hj]
        · intro j hj
          exact modifiedTaylorPoly_iteratedDeriv_gt_eq_zero hab ⌊s⌋₊ _ u hj
        · simp_rw [hQM_const]
          have hmem : u.1 ∈ intervalHsSubmodule a b s := u.2
          rw [mem_intervalHsSubmodule_iff] at hmem
          have hE_fin : FiniteElement.slobodeckijEnergy1D (Int.fract s) a b g < ⊤ :=
            hmem.resolve_left hfr0
          have hbd := setIntegral_sub_average_sq_le_slobodeckij hab hfr_pos (Lp.memLp _) hE_fin
          have hexp : μ - (⌊s⌋₊ : ℝ) = Int.fract s := by rw [hμ_eq]; linarith
          have hE_le : (FiniteElement.slobodeckijEnergy1D (Int.fract s) a b g).toReal ≤
              intervalHsNormSq u := by
            rw [intervalHsNormSq_def]
            simp only [hfr0, ↓reduceIte]
            linarith [sq_nonneg ‖u.1‖]
          rw [hexp, one_mul]
          exact hbd.trans (mul_le_mul_of_nonneg_left hE_le (by positivity))

private lemma poly_eval_sub_left_eq_integral_deriv (P : ℝ[X]) (a t : ℝ) :
    P.eval t - P.eval a = ∫ r in a..t, P.derivative.eval r := by
  have hd : ∀ x ∈ uIcc a t, HasDerivAt (fun r ↦ P.eval r) (P.derivative.eval x) x :=
    fun x _ ↦ P.hasDerivAt x
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Polynomial.continuous _).intervalIntegrable a t)).symm

private lemma memLp_poly_Ioo (a b : ℝ) (P : ℝ[X]) :
    MemLp (fun r ↦ P.eval r) 2 (volume.restrict (Ioo a b)) :=
  (Lp.memLp (TauCeti.Wkp.value ⌊(0 : ℝ)⌋₊ (intervalHsOfPolynomial a b 0 P).1)).ae_eq
    (intervalHsOfPolynomial_value_ae_eq a b 0 P)

private lemma taylor_residual_step_down {a b s : ℝ} (hab : a < b) {j : ℕ} (hjl : j + 1 ≤ ⌊s⌋₊)
    (u : IntervalHs a b s) (Q : ℝ[X])
    (ha_eq : (Polynomial.derivative^[j] Q).eval a =
      intervalHsTrace hab j u ⟨a, left_mem_Icc.mpr hab.le⟩) :
    ∫ t in Ioo a b,
      (wkpIntervalDeriv a b ⌊s⌋₊ j u.1 t - (Polynomial.derivative^[j] Q).eval t) ^ 2 ≤
      (b - a) ^ 2 * ∫ r in Ioo a b,
        (wkpIntervalDeriv a b ⌊s⌋₊ (j + 1) u.1 r -
          (Polynomial.derivative^[j + 1] Q).eval r) ^ 2 := by
  let g : ℝ → ℝ := fun r ↦ wkpIntervalDeriv a b ⌊s⌋₊ (j + 1) u.1 r -
    (Polynomial.derivative^[j + 1] Q).eval r
  have hg_memLp : MemLp g 2 (volume.restrict (Ioo a b)) :=
    (Lp.memLp _).sub (memLp_poly_Ioo a b _)
  have hu_ftc := wkpIntervalDeriv_ae_eq_trace_add_integral hab hjl u
  have hae_eq : (fun t ↦ (wkpIntervalDeriv a b ⌊s⌋₊ j u.1 t -
      (Polynomial.derivative^[j] Q).eval t) ^ 2) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ (∫ r in a..t, g r) ^ 2 := by
    filter_upwards [hu_ftc, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, ← ha_eq]
    have hpoly := poly_eval_sub_left_eq_integral_deriv (Polynomial.derivative^[j] Q) a t
    rw [← Function.comp_apply (f := Polynomial.derivative), ← Function.iterate_succ'] at hpoly
    have hsub : uIcc a t ⊆ uIcc a b :=
      uIcc_subset_uIcc_left (Icc_subset_uIcc (Ioo_subset_Icc_self htI))
    have : IsFiniteMeasure (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
      Real.isFiniteMeasure_restrict_Ioo a b
    have hii_u : IntervalIntegrable (wkpIntervalDeriv a b ⌊s⌋₊ (j + 1) u.1) volume a t :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr
        ((Lp.memLp (wkpIntervalDeriv a b ⌊s⌋₊ (j + 1) u.1)).integrable one_le_two)).mono_set hsub
    have hii_p : IntervalIntegrable (fun r ↦ (Polynomial.derivative^[j + 1] Q).eval r) volume a t :=
      (Polynomial.continuous _).intervalIntegrable a t
    have hint_sub : ∫ r in a..t, g r =
        (∫ r in a..t, wkpIntervalDeriv a b ⌊s⌋₊ (j + 1) u.1 r) -
          ∫ r in a..t, (Polynomial.derivative^[j + 1] Q).eval r :=
      intervalIntegral.integral_sub hii_u hii_p
    congr 1; linarith
  rw [integral_congr_ae hae_eq]
  exact setIntegral_sq_primitive_from_left_le hab hg_memLp

private lemma taylor_endpoint_trace_sq_le_from_deriv {a b s : ℝ} (hab : a < b) {j : ℕ}
    (hjl : j + 1 ≤ ⌊s⌋₊) (u : IntervalHs a b s) (Q : ℝ[X])
    (ha_eq : (Polynomial.derivative^[j] Q).eval a =
      intervalHsTrace hab j u ⟨a, left_mem_Icc.mpr hab.le⟩) (p : Icc a b) :
    (intervalHsTrace hab j u p - (Polynomial.derivative^[j] Q).eval p.1) ^ 2 ≤
      (b - a) * ∫ r in Ioo a b,
        (wkpIntervalDeriv a b ⌊s⌋₊ (j + 1) u.1 r -
          (Polynomial.derivative^[j + 1] Q).eval r) ^ 2 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have : IsFiniteMeasure (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
    Real.isFiniteMeasure_restrict_Ioo a b
  let pt_a : Icc a b := ⟨a, left_mem_Icc.mpr hab.le⟩
  obtain ⟨_, hgrad, htr⟩ := wkpFirstOrderSlice_props hab ⌊s⌋₊ j hjl u.1
  have hj_lt : j < ⌊s⌋₊ := by omega
  have hftc_u := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hab
    (wkpFirstOrderSlice ⌊s⌋₊ j u.1) pt_a p
  rw [← hgrad, ← htr, ← intervalHsTrace_of_lt hab hj_lt] at hftc_u
  have hpta_val : (pt_a : ℝ) = a := rfl
  rw [hpta_val] at hftc_u
  have hpoly := poly_eval_sub_left_eq_integral_deriv (Polynomial.derivative^[j] Q) a p.1
  rw [← Function.comp_apply (f := Polynomial.derivative), ← Function.iterate_succ'] at hpoly
  let g : ℝ → ℝ := fun r ↦ wkpIntervalDeriv a b ⌊s⌋₊ (j + 1) u.1 r -
    (Polynomial.derivative^[j + 1] Q).eval r
  have hg_memLp : MemLp g 2 (volume.restrict (Ioo a b)) :=
    (Lp.memLp _).sub (memLp_poly_Ioo a b _)
  have hsub_uIcc : uIcc a p.1 ⊆ uIcc a b := uIcc_subset_uIcc_left (Icc_subset_uIcc p.2)
  have hii_u : IntervalIntegrable (wkpIntervalDeriv a b ⌊s⌋₊ (j + 1) u.1) volume a p.1 :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr
      ((Lp.memLp (wkpIntervalDeriv a b ⌊s⌋₊ (j + 1) u.1)).integrable one_le_two)).mono_set hsub_uIcc
  have hii_p : IntervalIntegrable (fun r ↦ (Polynomial.derivative^[j + 1] Q).eval r)
      volume a p.1 := (Polynomial.continuous _).intervalIntegrable a p.1
  have hdiff_eq : intervalHsTrace hab j u p - (Polynomial.derivative^[j] Q).eval p.1 =
      ∫ r in a..p.1, g r := by
    have hint_sub : ∫ r in a..p.1, g r =
        (∫ r in a..p.1, wkpIntervalDeriv a b ⌊s⌋₊ (j + 1) u.1 r) -
          ∫ r in a..p.1, (Polynomial.derivative^[j + 1] Q).eval r :=
      intervalIntegral.integral_sub hii_u hii_p
    linarith
  rw [hdiff_eq]
  exact primitive_sq_le_sub_mul_integral_sq hab hg_memLp p.2.1 p.2.2

private lemma hermite_right_residual_deriv1 {a b gb0 gb1 : ℝ} (hab : a < b) (x : ℝ) :
    let H := CubicSpline.hermitePoly a b 0 gb0 0 gb1
    let m := (gb0 - 0) / (b - a)
    H.derivative.derivative.eval x =
      (gb1 * (6 * (x - a) - 2 * (b - a)) + m * (6 * (b - a) - 12 * (x - a))) / (b - a) ^ 2 := by
  intro H m
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [← deriv_eval_eq_eval_derivative H.derivative x]
  have hfn : (fun y ↦ H.derivative.eval y) =
      fun y ↦ gb1 * (3 * ((y - a) / (b - a)) ^ 2 - 2 * ((y - a) / (b - a))) +
        m * (6 * ((y - a) / (b - a)) - 6 * ((y - a) / (b - a)) ^ 2) := by
    ext y
    have hy : y = a + ((y - a) / (b - a)) * (b - a) := by field_simp [hba.ne']; ring
    conv_lhs => rw [hy]; dsimp [H]
    rw [CubicSpline.eval_derivative_hermitePoly_cardinal hab.ne]; ring
  rw [hfn]
  have hτd : HasDerivAt (fun y ↦ (y - a) / (b - a)) (1 / (b - a)) x :=
    ((hasDerivAt_id x).sub_const a).div_const (b - a)
  have hd : HasDerivAt
      (fun y ↦ gb1 * (3 * ((y - a) / (b - a)) ^ 2 - 2 * ((y - a) / (b - a))) +
        m * (6 * ((y - a) / (b - a)) - 6 * ((y - a) / (b - a)) ^ 2))
      (gb1 * (3 * ((2 : ℕ) * ((x - a) / (b - a)) ^ 1 * (1 / (b - a))) - 2 * (1 / (b - a))) +
        m * (6 * (1 / (b - a)) - 6 * ((2 : ℕ) * ((x - a) / (b - a)) ^ 1 * (1 / (b - a))))) x :=
    (((hτd.pow 2).const_mul 3 |>.sub (hτd.const_mul 2)).const_mul gb1).add
      (((hτd.const_mul 6).sub ((hτd.pow 2).const_mul 6)).const_mul m)
  rw [hd.deriv]; push_cast; field_simp [hba.ne']; ring

private lemma hermite_right_residual_deriv2 {a b gb0 gb1 : ℝ} (hab : a < b) (t : ℝ) :
    let H := CubicSpline.hermitePoly a b 0 gb0 0 gb1
    let m := (gb0 - 0) / (b - a)
    H.derivative.derivative.derivative.eval t = (6 * gb1 - 12 * m) / (b - a) ^ 2 := by
  intro H m
  rw [← deriv_eval_eq_eval_derivative H.derivative.derivative t,
    show (fun x ↦ H.derivative.derivative.eval x) = _ from
      funext (hermite_right_residual_deriv1 hab)]
  have hd : HasDerivAt
      (fun x ↦ (gb1 * (6 * (x - a) - 2 * (b - a)) +
        ((gb0 - 0) / (b - a)) * (6 * (b - a) - 12 * (x - a))) / (b - a) ^ 2)
      ((gb1 * (6 * 1) + ((gb0 - 0) / (b - a)) * (0 - 12 * 1)) / (b - a) ^ 2) t :=
    (((((hasDerivAt_id t).sub_const a).const_mul 6 |>.sub_const
      (2 * (b - a))).const_mul gb1).add
      ((hasDerivAt_const t (6 * (b - a)) |>.sub
        (((hasDerivAt_id t).sub_const a).const_mul 12)).const_mul
          ((gb0 - 0) / (b - a)))).div_const ((b - a) ^ 2)
  rw [hd.deriv]; dsimp [m]; ring

private lemma hermite_right_residual_abs_le {a b gb0 gb1 M_H : ℝ} (hab : a < b) (hMH : 0 ≤ M_H)
    (hgb0 : |gb0| ≤ (b - a) ^ 3 * M_H) (hgb1 : |gb1| ≤ (b - a) ^ 2 * M_H)
    {j : ℕ} (hj : j ≤ 3) {t : ℝ} (ht : t ∈ Icc a b) :
    |(Polynomial.derivative^[j] (CubicSpline.hermitePoly a b 0 gb0 0 gb1)).eval t| ≤
      18 * (b - a) ^ (3 - j) * M_H := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hta_nn : 0 ≤ t - a := sub_nonneg.mpr ht.1
  set H := CubicSpline.hermitePoly a b 0 gb0 0 gb1
  set m := (gb0 - 0) / (b - a)
  have hm_bd : |m| ≤ (b - a) ^ 2 * M_H := by
    dsimp [m]; rw [sub_zero, abs_div, abs_of_pos hba, div_le_iff₀ hba]
    linarith [show (b - a) ^ 2 * M_H * (b - a) = (b - a) ^ 3 * M_H by ring]
  interval_cases j
  · simp only [Function.iterate_zero, id_eq, Nat.sub_zero]
    set τ := (t - a) / (b - a)
    have hτ0 : 0 ≤ τ := div_nonneg hta_nn hba.le
    have hτ1 : τ ≤ 1 := (div_le_one hba).mpr (sub_le_sub_right ht.2 a)
    have ht_eq : t = a + τ * (b - a) := by dsimp [τ]; field_simp [hba.ne']; ring
    rw [ht_eq]; dsimp [H]; rw [CubicSpline.eval_hermitePoly_cardinal hab.ne]
    simp only [zero_mul, zero_add, mul_zero, add_zero]
    have hw1_nn : 0 ≤ 3 * τ ^ 2 - 2 * τ ^ 3 := by nlinarith [sq_nonneg τ]
    have hw1_le : 3 * τ ^ 2 - 2 * τ ^ 3 ≤ 1 := by
      have : 1 - (3 * τ ^ 2 - 2 * τ ^ 3) = (1 - τ) ^ 2 * (1 + 2 * τ) := by ring
      nlinarith [sq_nonneg (1 - τ)]
    have hw2_nn : 0 ≤ τ ^ 2 * (1 - τ) := mul_nonneg (sq_nonneg τ) (sub_nonneg.mpr hτ1)
    have hw2_le : τ ^ 2 * (1 - τ) ≤ 1 := by nlinarith [sq_nonneg τ, pow_nonneg hτ0 3]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hw1_nn, abs_mul, abs_mul, abs_of_pos hba, abs_of_nonneg hw2_nn]
    have p1 : |gb0| * (3 * τ ^ 2 - 2 * τ ^ 3) ≤ (b - a) ^ 3 * M_H :=
      (mul_le_mul hgb0 hw1_le hw1_nn (by positivity)).trans_eq (mul_one _)
    have hb1 : (b - a) * |gb1| ≤ (b - a) ^ 3 * M_H := by
      have := mul_le_mul_of_nonneg_left hgb1 hba.le
      linarith [show (b - a) * ((b - a) ^ 2 * M_H) = (b - a) ^ 3 * M_H by ring]
    have p2 : (b - a) * |gb1| * (τ ^ 2 * (1 - τ)) ≤ (b - a) ^ 3 * M_H :=
      (mul_le_mul hb1 hw2_le hw2_nn (by positivity)).trans_eq (mul_one _)
    linarith [show 0 ≤ (b - a) ^ 3 * M_H by positivity]
  · simp only [Function.iterate_one, Nat.reduceSub]
    set τ := (t - a) / (b - a)
    have hτ0 : 0 ≤ τ := div_nonneg hta_nn hba.le
    have hτ1 : τ ≤ 1 := (div_le_one hba).mpr (sub_le_sub_right ht.2 a)
    have ht_eq : t = a + τ * (b - a) := by dsimp [τ]; field_simp [hba.ne']; ring
    rw [ht_eq]; dsimp [H]; rw [CubicSpline.eval_derivative_hermitePoly_cardinal hab.ne]
    rw [show 3 * (0 + gb1 - 2 * m) * τ ^ 2 + 2 * (3 * m - 2 * 0 - gb1) * τ + 0 =
      gb1 * (3 * τ ^ 2 - 2 * τ) + m * (6 * τ - 6 * τ ^ 2) by ring]
    have hv1 : |3 * τ ^ 2 - 2 * τ| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (3 * τ - 1)],
      by
        have : 1 - (3 * τ ^ 2 - 2 * τ) = (1 - τ) * (1 + 3 * τ) := by ring
        nlinarith [mul_nonneg (sub_nonneg.mpr hτ1) (by linarith : 0 ≤ 1 + 3 * τ)]⟩
    have hv2_nn : 0 ≤ 6 * τ - 6 * τ ^ 2 := by
      have : 6 * τ - 6 * τ ^ 2 = 6 * τ * (1 - τ) := by ring
      nlinarith [mul_nonneg hτ0 (sub_nonneg.mpr hτ1)]
    have hv2 : 6 * τ - 6 * τ ^ 2 ≤ 2 := by
      have : 2 - (6 * τ - 6 * τ ^ 2) = 6 * (τ - 1 / 2) ^ 2 + 1 / 2 := by ring
      nlinarith [sq_nonneg (τ - 1 / 2)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hv2_nn]
    have p1 : |gb1| * |3 * τ ^ 2 - 2 * τ| ≤ (b - a) ^ 2 * M_H :=
      (mul_le_mul hgb1 hv1 (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    have p2 : |m| * (6 * τ - 6 * τ ^ 2) ≤ 2 * (b - a) ^ 2 * M_H :=
      (mul_le_mul hm_bd hv2 hv2_nn (by positivity)).trans_eq (by ring)
    linarith [show 0 ≤ (b - a) ^ 2 * M_H by positivity]
  · simp only [Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply,
      Nat.reduceSub, pow_one]
    rw [hermite_right_residual_deriv1 hab t, abs_div, abs_pow, abs_of_pos hba,
      div_le_iff₀ (pow_pos hba 2)]
    have hb1 : |6 * (t - a) - 2 * (b - a)| ≤ 4 * (b - a) :=
      abs_le.mpr ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
    have hb2 : |6 * (b - a) - 12 * (t - a)| ≤ 6 * (b - a) :=
      abs_le.mpr ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
    have hp1 : |gb1 * (6 * (t - a) - 2 * (b - a))| ≤ 4 * (b - a) ^ 3 * M_H := by
      rw [abs_mul]
      exact (mul_le_mul hgb1 hb1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hp2 : |m * (6 * (b - a) - 12 * (t - a))| ≤ 6 * (b - a) ^ 3 * M_H := by
      rw [abs_mul]
      exact (mul_le_mul hm_bd hb2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hsum := (abs_add_le _ _).trans (add_le_add hp1 hp2)
    linarith [show 0 ≤ (b - a) ^ 3 * M_H by positivity,
      show 18 * (b - a) * M_H * (b - a) ^ 2 = 18 * (b - a) ^ 3 * M_H by ring]
  · simp only [Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply,
      Nat.sub_self, pow_zero, mul_one]
    rw [hermite_right_residual_deriv2 hab t, abs_div, abs_pow, abs_of_pos hba,
      div_le_iff₀ (pow_pos hba 2)]
    have h6 : |6 * gb1| ≤ 6 * ((b - a) ^ 2 * M_H) := by
      rw [abs_mul, abs_of_pos (by norm_num)]; linarith
    have h12 : |12 * m| ≤ 12 * ((b - a) ^ 2 * M_H) := by
      rw [abs_mul, abs_of_pos (by norm_num)]; linarith
    have hsub := (abs_sub (6 * gb1) (12 * m)).trans (add_le_add h6 h12)
    linarith [show 18 * M_H * (b - a) ^ 2 = 18 * ((b - a) ^ 2 * M_H) by ring]

/-- **Local Hermite--Taylor polynomial approximation on `IntervalHs a b s` (`s > 7/2`, `k ≥ 3`)**:
there exists `C > 0` depending only on `(k, s)` such that for every interval `a < b` and every
`u ∈ IntervalHs a b s`, there exists `P ∈ Polynomial.degreeLE ℝ k` matching the four clamped
Hermite endpoint traces `(u(a), u(b), u'(a), u'(b))` and satisfying optimal `h^{μ - j}` bounds
(`h = b - a`, `μ = min((k : ℝ) + 1, s)`) for:
* cellwise `L²` derivative errors (`0 ≤ j ≤ 3`):
  `∫_{a}^{b} (u^{(j)}(t) - P^{(j)}(t))² dt ≤ C h^{2(μ - j)} ‖u‖_{H^s(a, b)}²`,
* endpoint trace errors (`0 ≤ j ≤ 3`, at every `p ∈ [a, b]`):
  `(u^{(j)}(p) - P^{(j)}(p))² ≤ C h^{2(μ - j) - 1} ‖u‖_{H^s(a, b)}²`. -/
theorem exists_hermiteTaylorPoly_approx {k : ℕ} (hk : 3 ≤ k) {s : ℝ} (hs : 7 / 2 < s) :
    let μ := min ((k : ℝ) + 1) s
    ∃ C > 0, ∀ {a b : ℝ} (hab : a < b) (u : IntervalHs a b s),
      let pt_a : Icc a b := ⟨a, left_mem_Icc.mpr hab.le⟩
      let pt_b : Icc a b := ⟨b, right_mem_Icc.mpr hab.le⟩
      ∃ P ∈ Polynomial.degreeLE ℝ k,
        P.eval a = intervalHsTrace hab 0 u pt_a ∧
        P.eval b = intervalHsTrace hab 0 u pt_b ∧
        P.derivative.eval a = intervalHsTrace hab 1 u pt_a ∧
        P.derivative.eval b = intervalHsTrace hab 1 u pt_b ∧
        (∀ j ≤ 3,
          ∫ t in Ioo a b,
            (wkpIntervalDeriv a b ⌊s⌋₊ j u.1 t -
              (Polynomial.derivative^[j] P).eval t) ^ 2 ≤
            C * (b - a) ^ (2 * (μ - (j : ℝ))) * intervalHsNormSq u) ∧
        (∀ j ≤ 3, ∀ p : Icc a b,
          (intervalHsTrace hab j u p - (Polynomial.derivative^[j] P).eval p.1) ^ 2 ≤
            C * (b - a) ^ (2 * (μ - (j : ℝ)) - 1) * intervalHsNormSq u) := by
  intro μ
  obtain ⟨M_top, C_top, hM3, hMfl, hMμ, hCtop_pos, htop⟩ :=
    exists_top_taylor_residual_sq_le k hs hk
  set C_tr3 : ℝ := if 1 / 2 < Int.fract s then fractionalMorreyConst1D (Int.fract s) ^ 2 else 1
  have hCtr3_pos : 0 < C_tr3 := by
    dsimp [C_tr3]; split_ifs with hfr
    · exact pow_pos (fractionalMorreyConst1D_pos hfr) 2
    · exact one_pos
  set C_all := 650 * (C_top + C_tr3)
  refine ⟨C_all, by positivity, fun {a b} hab u ↦ ?_⟩
  intro pt_a pt_b
  have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨Q, hQ_deg, hQ_left, hQ_gt, hQ_case3, hQ_top⟩ := htop hab u
  have hQ_L2 : ∀ j ≤ M_top,
      ∫ t in Ioo a b,
        (wkpIntervalDeriv a b ⌊s⌋₊ j u.1 t - (Polynomial.derivative^[j] Q).eval t) ^ 2 ≤
        C_top * (b - a) ^ (2 * (μ - (j : ℝ))) * intervalHsNormSq u := by
    intro j hj
    obtain ⟨d, rfl⟩ : ∃ d, j = M_top - d := ⟨M_top - j, by omega⟩
    clear hj
    induction d with
    | zero => simpa using hQ_top
    | succ d ih =>
        by_cases hd : d < M_top
        · have hsub_eq : M_top - d = (M_top - (d + 1)) + 1 := by omega
          have hjl : (M_top - (d + 1)) + 1 ≤ ⌊s⌋₊ := by omega
          have ha_j := hQ_left (M_top - (d + 1)) (by omega)
          have hstep := taylor_residual_step_down hab hjl u Q ha_j
          rw [← hsub_eq] at hstep
          refine hstep.trans ((mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans_eq ?_)
          have hexp : (b - a) ^ 2 * (b - a) ^ (2 * (μ - ((M_top - d : ℕ) : ℝ))) =
              (b - a) ^ (2 * (μ - ((M_top - (d + 1) : ℕ) : ℝ))) := by
            rw [← Real.rpow_natCast (b - a) 2, ← Real.rpow_add hba]
            congr 1
            have hcast : ((M_top - d : ℕ) : ℝ) = ((M_top - (d + 1) : ℕ) : ℝ) + 1 := by
              exact_mod_cast hsub_eq
            rw [hcast]; ring
          calc (b - a) ^ 2 * (C_top * (b - a) ^ (2 * (μ - ((M_top - d : ℕ) : ℝ))) *
                intervalHsNormSq u)
              = C_top * ((b - a) ^ 2 * (b - a) ^ (2 * (μ - ((M_top - d : ℕ) : ℝ)))) *
                  intervalHsNormSq u := by ring
            _ = C_top * (b - a) ^ (2 * (μ - ((M_top - (d + 1) : ℕ) : ℝ))) *
                  intervalHsNormSq u := by rw [hexp]
        · have heq0 : M_top - (d + 1) = M_top - d := by omega
          rwa [heq0]
  have hQ_trace : ∀ j ≤ 3, ∀ p : Icc a b,
      (intervalHsTrace hab j u p - (Polynomial.derivative^[j] Q).eval p.1) ^ 2 ≤
        (C_top + C_tr3) * (b - a) ^ (2 * (μ - (j : ℝ)) - 1) * intervalHsNormSq u := by
    intro j hj p
    by_cases hj_lt_M : j < M_top
    · have hjl : j + 1 ≤ ⌊s⌋₊ := by omega
      have h1 := taylor_endpoint_trace_sq_le_from_deriv hab hjl u Q (hQ_left j hj_lt_M) p
      have h2 := hQ_L2 (j + 1) (by omega)
      have h3 : (b - a) * (C_top * (b - a) ^ (2 * (μ - ((j + 1 : ℕ) : ℝ))) * intervalHsNormSq u) =
          C_top * (b - a) ^ (2 * (μ - (j : ℝ)) - 1) * intervalHsNormSq u := by
        have hexp : (b - a) * (b - a) ^ (2 * (μ - ((j + 1 : ℕ) : ℝ))) =
            (b - a) ^ (2 * (μ - (j : ℝ)) - 1) := by
          have hr := (Real.rpow_add hba 1 (2 * (μ - ((j + 1 : ℕ) : ℝ)))).symm
          rw [Real.rpow_one] at hr
          exact hr.trans (congrArg _ (by push_cast; ring))
        calc (b - a) * (C_top * (b - a) ^ (2 * (μ - ((j + 1 : ℕ) : ℝ))) * intervalHsNormSq u)
            = C_top * ((b - a) * (b - a) ^ (2 * (μ - ((j + 1 : ℕ) : ℝ)))) *
                intervalHsNormSq u := by ring
          _ = C_top * (b - a) ^ (2 * (μ - (j : ℝ)) - 1) * intervalHsNormSq u := by rw [hexp]
      have hle_sum : C_top * (b - a) ^ (2 * (μ - (j : ℝ)) - 1) * intervalHsNormSq u ≤
          (C_top + C_tr3) * (b - a) ^ (2 * (μ - (j : ℝ)) - 1) * intervalHsNormSq u :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hba.le _))
          (intervalHsNormSq_nonneg u)
      exact (h1.trans ((mul_le_mul_of_nonneg_left h2 hba.le).trans_eq h3)).trans hle_sum
    · have hj3 : j = 3 := by omega
      rcases hQ_case3 with hgt3 | ⟨hM3_eq, hfl3_eq, hfr_half, hQ3_a⟩
      · omega
      · subst hj3
        have hQ3_const : ∀ t, (Polynomial.derivative^[3] Q).eval t =
            intervalHsTrace hab 3 u pt_a := by
          intro t
          have hdeg_dQ : (Polynomial.derivative^[3] Q).natDegree = 0 := by
            rw [← Polynomial.derivative_eq_zero,
              ← Function.comp_apply (f := Polynomial.derivative), ← Function.iterate_succ']
            exact hQ_gt 4 (by omega)
          rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg_dQ] at hQ3_a ⊢
          simpa using hQ3_a
        rw [hQ3_const p.1]
        have hhold : |intervalHsTrace hab 3 u p - intervalHsTrace hab 3 u pt_a| ≤
            fractionalMorreyConst1D (Int.fract s) *
              Real.sqrt (FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
                (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u.1)).toReal *
              |p.1 - (pt_a : ℝ)| ^ (Int.fract s - 1 / 2) := by
          have hh := (intervalHsTrace_holder_bound hab hfr_half u).1 p pt_a
          rwa [← hfl3_eq]
        have hp_sub : |p.1 - (pt_a : ℝ)| ≤ b - a := by
          change |p.1 - a| ≤ b - a
          rw [abs_of_nonneg (sub_nonneg.mpr p.2.1)]; linarith [p.2.2]
        have hrp_le : |p.1 - (pt_a : ℝ)| ^ (Int.fract s - 1 / 2) ≤
            (b - a) ^ (Int.fract s - 1 / 2) :=
          Real.rpow_le_rpow (abs_nonneg _) hp_sub (by linarith)
        have hcm_nn : 0 ≤ fractionalMorreyConst1D (Int.fract s) *
            Real.sqrt (FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
              (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u.1)).toReal :=
          mul_nonneg (fractionalMorreyConst1D_pos hfr_half).le (Real.sqrt_nonneg _)
        have hhold2 := hhold.trans (mul_le_mul_of_nonneg_left hrp_le hcm_nn)
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hhold2 2
        rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg,
          ← Real.rpow_natCast ((b - a) ^ (Int.fract s - 1 / 2)) 2, Nat.cast_ofNat,
          ← Real.rpow_mul hba.le] at hsq
        have hCtr_eq : fractionalMorreyConst1D (Int.fract s) ^ 2 = C_tr3 := by
          dsimp [C_tr3]; simp only [hfr_half, ↓reduceIte]
        have hs_d : (3 : ℝ) + Int.fract s = s := by
          have hfl := Int.floor_add_fract s
          have hnat : (⌊s⌋ : ℝ) = 3 := by
            have hn : (⌊s⌋ : ℝ) = (⌊s⌋₊ : ℝ) := by
              exact_mod_cast (Int.natCast_floor_eq_floor (by linarith : 0 ≤ s)).symm
            rw [hn, hfl3_eq]; norm_num
          linarith
        have hμ_s : μ = s := min_eq_right (by
          have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have := Int.fract_lt_one s
          linarith)
        have hexp_eq : (Int.fract s - 1 / 2) * 2 = 2 * (μ - (3 : ℝ)) - 1 := by
          rw [hμ_s]; linarith
        rw [hCtr_eq, hexp_eq] at hsq
        have hfr_ne0 : Int.fract s ≠ 0 := by linarith
        have hE_le : (FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
            (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u.1)).toReal ≤ intervalHsNormSq u := by
          rw [intervalHsNormSq_def]
          simp only [hfr_ne0, ↓reduceIte]
          linarith [sq_nonneg ‖u.1‖]
        have hstep1 : (intervalHsTrace hab 3 u p - intervalHsTrace hab 3 u pt_a) ^ 2 ≤
            C_tr3 * (b - a) ^ (2 * (μ - (3 : ℝ)) - 1) * intervalHsNormSq u :=
          hsq.trans ((mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hE_le hCtr3_pos.le)
            (Real.rpow_nonneg hba.le _)).trans_eq (by ring))
        have h2 : C_tr3 * (b - a) ^ (2 * (μ - (3 : ℝ)) - 1) * intervalHsNormSq u ≤
            (C_top + C_tr3) * (b - a) ^ (2 * (μ - (3 : ℝ)) - 1) * intervalHsNormSq u :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hba.le _))
            (intervalHsNormSq_nonneg u)
        exact hstep1.trans h2
  have hQ0a : (Polynomial.derivative^[0] Q).eval a = intervalHsTrace hab 0 u pt_a :=
    hQ_left 0 (by omega)
  have hQ1a : (Polynomial.derivative^[1] Q).eval a = intervalHsTrace hab 1 u pt_a :=
    hQ_left 1 (by omega)
  simp only [Function.iterate_zero, id_eq] at hQ0a
  simp only [Function.iterate_one] at hQ1a
  set gb0 := intervalHsTrace hab 0 u pt_b - Q.eval b
  set gb1 := intervalHsTrace hab 1 u pt_b - Q.derivative.eval b
  let H := CubicSpline.hermitePoly a b 0 gb0 0 gb1
  let P := Q + H
  have hP_deg : P ∈ Polynomial.degreeLE ℝ k := by
    refine Submodule.add_mem _ hQ_deg ?_
    rw [Polynomial.mem_degreeLE]
    exact Polynomial.degree_le_of_natDegree_le
      ((CubicSpline.natDegree_hermitePoly_le ..).trans hk)
  have hPa : P.eval a = intervalHsTrace hab 0 u pt_a := by simp [P, H, hQ0a]
  have hPb : P.eval b = intervalHsTrace hab 0 u pt_b := by
    simp [P, H, gb0, CubicSpline.eval_hermitePoly_right hab.ne]
  have hPda : P.derivative.eval a = intervalHsTrace hab 1 u pt_a := by simp [P, H, hQ1a]
  have hPdb : P.derivative.eval b = intervalHsTrace hab 1 u pt_b := by
    simp [P, H, gb1, CubicSpline.eval_derivative_hermitePoly_right hab.ne]
  set K := C_top + C_tr3
  have hK_pos : 0 < K := by positivity
  set M_H := Real.sqrt (K * intervalHsNormSq u) * (b - a) ^ (μ - 7 / 2)
  have hMH_nn : 0 ≤ M_H := by positivity
  have hgb0_bd : |gb0| ≤ (b - a) ^ 3 * M_H := by
    have htr0 := hQ_trace 0 (by omega) pt_b
    simp only [Function.iterate_zero, id_eq, Nat.cast_zero, sub_zero] at htr0
    have hptb : (pt_b : ℝ) = b := rfl
    rw [hptb] at htr0
    change gb0 ^ 2 ≤ K * (b - a) ^ (2 * μ - 1) * intervalHsNormSq u at htr0
    have hsq_rhs : K * (b - a) ^ (2 * μ - 1) * intervalHsNormSq u =
        ((b - a) ^ 3 * M_H) ^ 2 := by
      dsimp [M_H]
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hK_pos.le (intervalHsNormSq_nonneg u))]
      have hpow6 : ((b - a) ^ 3) ^ 2 * ((b - a) ^ (μ - 7 / 2)) ^ 2 =
          (b - a) ^ (2 * μ - 1) := by
        rw [show ((b - a) ^ 3) ^ 2 = (b - a) ^ (6 : ℕ) by ring,
          ← Real.rpow_natCast (b - a) 6, ← Real.rpow_natCast ((b - a) ^ (μ - 7 / 2)) 2,
          ← Real.rpow_mul hba.le, ← Real.rpow_add hba]
        congr 1; push_cast; ring
      rw [← hpow6]; ring
    rw [hsq_rhs] at htr0
    exact (sq_le_sq.mp htr0).trans_eq (abs_of_nonneg (by positivity))
  have hgb1_bd : |gb1| ≤ (b - a) ^ 2 * M_H := by
    have htr1 := hQ_trace 1 (by omega) pt_b
    simp only [Function.iterate_one, Nat.cast_one] at htr1
    have hptb : (pt_b : ℝ) = b := rfl
    rw [hptb] at htr1
    change gb1 ^ 2 ≤ K * (b - a) ^ (2 * (μ - 1) - 1) * intervalHsNormSq u at htr1
    have hsq_rhs : K * (b - a) ^ (2 * (μ - 1) - 1) * intervalHsNormSq u =
        ((b - a) ^ 2 * M_H) ^ 2 := by
      dsimp [M_H]
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hK_pos.le (intervalHsNormSq_nonneg u))]
      have hpow4 : ((b - a) ^ 2) ^ 2 * ((b - a) ^ (μ - 7 / 2)) ^ 2 =
          (b - a) ^ (2 * (μ - 1) - 1) := by
        rw [show ((b - a) ^ 2) ^ 2 = (b - a) ^ (4 : ℕ) by ring,
          ← Real.rpow_natCast (b - a) 4, ← Real.rpow_natCast ((b - a) ^ (μ - 7 / 2)) 2,
          ← Real.rpow_mul hba.le, ← Real.rpow_add hba]
        congr 1; push_cast; ring
      rw [← hpow4]; ring
    rw [hsq_rhs] at htr1
    exact (sq_le_sq.mp htr1).trans_eq (abs_of_nonneg (by positivity))
  have hH_pt : ∀ j ≤ 3, ∀ t ∈ Icc a b,
      ((Polynomial.derivative^[j] H).eval t) ^ 2 ≤
        324 * K * (b - a) ^ (2 * (μ - (j : ℝ)) - 1) * intervalHsNormSq u := by
    intro j hj t ht
    have habs_H := hermite_right_residual_abs_le hab hMH_nn hgb0_bd hgb1_bd hj ht
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs_H 2
    rw [sq_abs] at hsq
    refine hsq.trans_eq ?_
    dsimp [M_H]
    rw [mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (mul_nonneg hK_pos.le (intervalHsNormSq_nonneg u))]
    have hexp : ((b - a) ^ (3 - j)) ^ 2 * ((b - a) ^ (μ - 7 / 2)) ^ 2 =
        (b - a) ^ (2 * (μ - (j : ℝ)) - 1) := by
      rw [← Real.rpow_natCast (b - a) (3 - j), ← Real.rpow_natCast ((b - a) ^ _) 2,
        ← Real.rpow_natCast ((b - a) ^ (μ - 7 / 2)) 2,
        ← Real.rpow_mul hba.le, ← Real.rpow_mul hba.le, ← Real.rpow_add hba]
      congr 1
      have hcast : ((3 - j : ℕ) : ℝ) = 3 - (j : ℝ) := Nat.cast_sub hj
      rw [hcast]; push_cast; ring
    calc (18 : ℝ) ^ 2 * ((b - a) ^ (3 - j)) ^ 2 *
          (K * intervalHsNormSq u * ((b - a) ^ (μ - 7 / 2)) ^ 2)
        = 324 * K * (((b - a) ^ (3 - j)) ^ 2 * ((b - a) ^ (μ - 7 / 2)) ^ 2) *
            intervalHsNormSq u := by ring
      _ = 324 * K * (b - a) ^ (2 * (μ - (j : ℝ)) - 1) * intervalHsNormSq u := by rw [hexp]
  have hadd_iter : ∀ (n : ℕ),
      Polynomial.derivative^[n] P = Polynomial.derivative^[n] Q + Polynomial.derivative^[n] H := by
    intro n; dsimp [P]
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ', Function.comp_apply, ih, map_add]; rfl
  refine ⟨P, hP_deg, hPa, hPb, hPda, hPdb, ?_, ?_⟩
  · intro j hj
    have hint_H : IntegrableOn (fun t ↦ ((Polynomial.derivative^[j] H).eval t) ^ 2)
        (Ioo a b) volume := (memLp_poly_Ioo a b _).integrable_sq
    have hH_L2 : ∫ t in Ioo a b, ((Polynomial.derivative^[j] H).eval t) ^ 2 ≤
        324 * K * (b - a) ^ (2 * (μ - (j : ℝ))) * intervalHsNormSq u := by
      calc ∫ t in Ioo a b, ((Polynomial.derivative^[j] H).eval t) ^ 2
          ≤ ∫ _ in Ioo a b,
              (324 * K * (b - a) ^ (2 * (μ - (j : ℝ)) - 1) * intervalHsNormSq u) :=
            setIntegral_mono_on hint_H (integrableOn_const (by simp)) measurableSet_Ioo
              fun t ht ↦ hH_pt j hj t (Ioo_subset_Icc_self ht)
        _ = 324 * K * (b - a) ^ (2 * (μ - (j : ℝ))) * intervalHsNormSq u := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
              ENNReal.toReal_ofReal hba.le]
            have hr : (b - a) * (b - a) ^ (2 * (μ - (j : ℝ)) - 1) =
                (b - a) ^ (2 * (μ - (j : ℝ))) := by
              have h := (Real.rpow_add hba 1 (2 * (μ - (j : ℝ)) - 1)).symm
              rw [Real.rpow_one] at h
              exact h.trans (congrArg _ (by ring))
            calc (b - a) * (324 * K * (b - a) ^ (2 * (μ - (j : ℝ)) - 1) * intervalHsNormSq u)
                = 324 * K * ((b - a) * (b - a) ^ (2 * (μ - (j : ℝ)) - 1)) *
                    intervalHsNormSq u := by ring
              _ = 324 * K * (b - a) ^ (2 * (μ - (j : ℝ))) * intervalHsNormSq u := by rw [hr]
    have hint_uQ : IntegrableOn
        (fun t ↦ (wkpIntervalDeriv a b ⌊s⌋₊ j u.1 t - (Polynomial.derivative^[j] Q).eval t) ^ 2)
        (Ioo a b) volume :=
      ((Lp.memLp _).sub (memLp_poly_Ioo a b _)).integrable_sq
    have hint_uP : IntegrableOn
        (fun t ↦ (wkpIntervalDeriv a b ⌊s⌋₊ j u.1 t - (Polynomial.derivative^[j] P).eval t) ^ 2)
        (Ioo a b) volume :=
      ((Lp.memLp _).sub (memLp_poly_Ioo a b _)).integrable_sq
    have hpt_split : ∀ t ∈ Ioo a b,
        (wkpIntervalDeriv a b ⌊s⌋₊ j u.1 t - (Polynomial.derivative^[j] P).eval t) ^ 2 ≤
          2 * (wkpIntervalDeriv a b ⌊s⌋₊ j u.1 t - (Polynomial.derivative^[j] Q).eval t) ^ 2 +
            2 * ((Polynomial.derivative^[j] H).eval t) ^ 2 := by
      intro t _
      rw [hadd_iter j, Polynomial.eval_add]
      set x := wkpIntervalDeriv a b ⌊s⌋₊ j u.1 t - (Polynomial.derivative^[j] Q).eval t
      set y := (Polynomial.derivative^[j] H).eval t
      have : (x - y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by nlinarith [sq_nonneg (x + y)]
      linarith [show wkpIntervalDeriv a b ⌊s⌋₊ j u.1 t -
        ((Polynomial.derivative^[j] Q).eval t + y) = x - y by ring]
    have hsum_int : ∫ t in Ioo a b,
        (wkpIntervalDeriv a b ⌊s⌋₊ j u.1 t - (Polynomial.derivative^[j] P).eval t) ^ 2 ≤
        2 * (∫ t in Ioo a b,
          (wkpIntervalDeriv a b ⌊s⌋₊ j u.1 t - (Polynomial.derivative^[j] Q).eval t) ^ 2) +
        2 * ∫ t in Ioo a b, ((Polynomial.derivative^[j] H).eval t) ^ 2 := by
      refine (setIntegral_mono_on hint_uP ((hint_uQ.const_mul 2).add (hint_H.const_mul 2))
        measurableSet_Ioo (fun t ht ↦ hpt_split t ht)).trans_eq ?_
      change ∫ t in Ioo a b,
        (2 * (wkpIntervalDeriv a b ⌊s⌋₊ j u.1 t - (Polynomial.derivative^[j] Q).eval t) ^ 2 +
          2 * ((Polynomial.derivative^[j] H).eval t) ^ 2) = _
      rw [integral_add (hint_uQ.const_mul 2) (hint_H.const_mul 2),
        integral_const_mul, integral_const_mul]
    have hQ_j := hQ_L2 j (hj.trans hM3)
    have hKQ : C_top * (b - a) ^ (2 * (μ - (j : ℝ))) * intervalHsNormSq u ≤
        K * (b - a) ^ (2 * (μ - (j : ℝ))) * intervalHsNormSq u :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (Real.rpow_nonneg hba.le _))
        (intervalHsNormSq_nonneg u)
    have h650 : (2 + 2 * 324 : ℝ) * K * (b - a) ^ (2 * (μ - (j : ℝ))) * intervalHsNormSq u =
        C_all * (b - a) ^ (2 * (μ - (j : ℝ))) * intervalHsNormSq u := by
      dsimp [C_all, K]; ring
    linarith
  · intro j hj p
    rw [hadd_iter j, Polynomial.eval_add]
    have h1 := hQ_trace j hj p
    have h2 := hH_pt j hj p.1 p.2
    set x := intervalHsTrace hab j u p - (Polynomial.derivative^[j] Q).eval p.1
    set y := (Polynomial.derivative^[j] H).eval p.1
    have hxy : (intervalHsTrace hab j u p -
        ((Polynomial.derivative^[j] Q).eval p.1 + y)) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
      have : (x - y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by nlinarith [sq_nonneg (x + y)]
      linarith [show intervalHsTrace hab j u p -
        ((Polynomial.derivative^[j] Q).eval p.1 + y) = x - y by ring]
    have h650 : (2 + 2 * 324 : ℝ) * K * (b - a) ^ (2 * (μ - (j : ℝ)) - 1) * intervalHsNormSq u =
        C_all * (b - a) ^ (2 * (μ - (j : ℝ)) - 1) * intervalHsNormSq u := by
      dsimp [C_all, K]; ring
    linarith

end NumericalAnalysis.DiscontinuousGalerkin
