/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_2_1P2.ExpSchwartz
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_2_1P2.SmoothMulCircle
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Periodization Operator $\Phi_\gamma$ on $\mathcal{S}_E(\mathbb{R}_{>0})$

For a scaling parameter $\gamma > 1$ (with period $T = \log \gamma > 0$), this module constructs
the periodization operator
$$(\Phi_\gamma f)(t) = \sum_{k \in \mathbb{Z}} f(\gamma^k t)
  = \sum_{k \in \mathbb{Z}} F(\log t + k \log \gamma)$$
from the exponentially decaying Schwartz space $\mathcal{S}_E(\mathbb{R}_{>0})$
(`ExpSchwartzPosReal`) onto the smooth periodic Fréchet space
$\mathcal{D}(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$ (`SmoothMulCircle γ`), proves smoothness,
commutation with the Euler operator $(t \partial_t)\Phi_\gamma(f) = \Phi_\gamma(t \partial_t f)$,
continuity (with explicit quantitative seminorm bounds), and constructs a smooth compactly
supported bump partition of unity yielding a continuous linear right inverse
$s_\gamma : \mathcal{D}(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}}) \to \mathcal{S}_E(\mathbb{R}_{>0})$
with $\Phi_\gamma \circ s_\gamma = \mathrm{id}$.

## Main declarations

- `PeriodicSchauder.periodizeLogFun`: raw periodization series
  $\sum_{k \in \mathbb{Z}} F(x + k \log \gamma)$.
- `PeriodicSchauder.periodizeCLM`: the continuous linear periodization operator $\Phi_\gamma$
  from `ExpSchwartzPosReal` to `SmoothMulCircle γ`.
- `PeriodicSchauder.periodizeCLM_eulerDerivCLM`: commutation
  $(t\partial_t)\Phi_\gamma(f) = \Phi_\gamma(t\partial_t f)$.
- `PeriodicSchauder.periodizeCLM_evalPos`: multiplicative-variable formula
  $(\Phi_\gamma f)(t) = \sum_{k \in \mathbb{Z}} f(\gamma^k t)$ for $t > 0$.
- `PeriodicSchauder.periodizeSectionCLM`: continuous linear section $s_\gamma$ constructed via a
  smooth compactly supported bump function $u$ normalized by $u_0 = \Phi_\gamma(u)$.
- `PeriodicSchauder.periodizeCLM_comp_sectionCLM`, `PeriodicSchauder.surjective_periodizeCLM`,
  `PeriodicSchauder.isOpenMap_periodizeCLM`: right-inverse identity, surjectivity, and openness.
- `PeriodicSchauder.periodizeDualCLM`: continuous dual transpose
  $\Phi_\gamma'$ and equicontinuity / strong-boundedness reflection on the strong dual.

## Source correspondence

- Section 4.2.1 (part 2/2): Continuity, smoothness, Euler commutation, surjectivity via bump
  section $\phi_u = (\phi \circ \pi) \cdot (u / u_0)$, and barrelled dual equicontinuity / strong
  boundedness for $\Phi_\gamma$.
-/

@[expose] public noncomputable section

open Filter Set Topology
open scoped BigOperators ContDiff NNReal Topology

namespace PeriodicSchauder

section Periodization

variable {γ : ℝ} [hγ : Fact (1 < γ)]

/-- Geometric-series constant dominating $\sum_{k \in \mathbb{Z}} e^{-N |x + k \log \gamma|}$
uniformly in $x \in \mathbb{R}$. -/
def periodizeGeomConst (γ : ℝ) : ℝ :=
  2 / (1 - Real.exp (-Real.log γ))

lemma periodizeGeomConst_pos : 0 < periodizeGeomConst γ := by
  have hT : 0 < Real.log γ := Real.log_pos hγ.out
  have hexp : Real.exp (-Real.log γ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hT)
  exact div_pos two_pos (sub_pos.mpr hexp)

private lemma summable_exp_neg_abs_int (c : ℝ) (hc : 0 < c) :
    Summable (fun k : ℤ ↦ Real.exp (-c * |(k : ℝ)|)) := by
  have hr : ‖Real.exp (-c)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    linarith
  have hnat : Summable (fun n : ℕ ↦ Real.exp (-c * |(n : ℝ)|)) := by
    refine (summable_geometric_of_norm_lt_one hr).congr fun n ↦ ?_
    rw [abs_of_nonneg (Nat.cast_nonneg n), ← Real.exp_nat_mul]
    congr 1; ring
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, hnat.congr fun n ↦ ?_⟩
  simp

private lemma tsum_int_eq_tsum_nat_add_tsum_neg_succ {f : ℤ → ℝ} (hf : Summable f) :
    ∑' k : ℤ, f k = (∑' n : ℕ, f (n : ℤ)) + ∑' n : ℕ, f (-(n + 1 : ℕ)) := by
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim (fun n : ℕ ↦ (n : ℤ)) (fun n : ℕ ↦ -((n + 1 : ℕ) : ℤ))
      invFun := fun k ↦ if 0 ≤ k then Sum.inl k.toNat else Sum.inr (-k - 1).toNat
      left_inv := fun s ↦ by
        rcases s with n | n
        · simp
        · simp; omega
      right_inv := fun k ↦ by
        by_cases hk : 0 ≤ k
        · simp [hk]
        · simp [hk]; omega }
  have h1 : (∑' k : ℤ, f k) = ∑' s : ℕ ⊕ ℕ, (f ∘ e) s := (e.tsum_eq f).symm
  rw [h1]
  have hf_e : Summable (f ∘ e) := e.summable_iff.2 hf
  have hL : Summable ((f ∘ e) ∘ Sum.inl) :=
    hf_e.comp_injective Sum.inl_injective
  have hR : Summable ((f ∘ e) ∘ Sum.inr) :=
    hf_e.comp_injective Sum.inr_injective
  simpa [e] using hL.tsum_sum hR

private lemma shift_expWeight_bound (N : ℕ) (x : ℝ) (k : ℤ) :
    Real.exp (-((N : ℝ) * |x + (k : ℝ) * Real.log γ|)) ≤
      Real.exp ((N : ℝ) * |x|) * Real.exp (-((N : ℝ) * Real.log γ) * |(k : ℝ)|) := by
  have hT : 0 < Real.log γ := Real.log_pos hγ.out
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have htri : |(k : ℝ)| * Real.log γ ≤ |x| + |x + (k : ℝ) * Real.log γ| := by
    have h1 : |(k : ℝ) * Real.log γ| = |(-x) + (x + (k : ℝ) * Real.log γ)| := by ring_nf
    rw [abs_mul, abs_of_pos hT] at h1
    calc |(k : ℝ)| * Real.log γ
        = |(-x) + (x + (k : ℝ) * Real.log γ)| := h1
      _ ≤ |-x| + |x + (k : ℝ) * Real.log γ| := abs_add_le _ _
      _ = |x| + |x + (k : ℝ) * Real.log γ| := by rw [abs_neg]
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  nlinarith

private lemma summable_inv_expWeight_shift (N : ℕ) (hN : 1 ≤ N) (x : ℝ) :
    Summable (fun k : ℤ ↦ (expWeight N (x + (k : ℝ) * Real.log γ))⁻¹) := by
  have hT : 0 < Real.log γ := Real.log_pos hγ.out
  have hc : 0 < (N : ℝ) * Real.log γ := mul_pos (by exact_mod_cast (by omega : 0 < N)) hT
  refine Summable.of_nonneg_of_le
    (fun k ↦ inv_nonneg.mpr (expWeight_pos N _).le) (fun k ↦ ?_)
    ((summable_exp_neg_abs_int ((N : ℝ) * Real.log γ) hc).mul_left (Real.exp ((N : ℝ) * |x|)))
  rw [expWeight_def, ← Real.exp_neg]
  exact shift_expWeight_bound (γ := γ) N x k

private lemma tsum_inv_expWeight_shift_le (N : ℕ) (hN : 1 ≤ N) (x : ℝ) :
    ∑' k : ℤ, (expWeight N (x + (k : ℝ) * Real.log γ))⁻¹ ≤ periodizeGeomConst γ := by
  have hT : 0 < Real.log γ := Real.log_pos hγ.out
  let m : ℤ := ⌊x / Real.log γ⌋
  let y : ℝ := x - (m : ℝ) * Real.log γ
  have hy0 : 0 ≤ y := by
    have hfl : (m : ℝ) ≤ x / Real.log γ := Int.floor_le _
    have hmul : (m : ℝ) * Real.log γ ≤ x := (le_div_iff₀ hT).mp hfl
    linarith
  have hy1 : y ≤ Real.log γ := by
    have hlt : x / Real.log γ < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul : x < ((m : ℝ) + 1) * Real.log γ := (div_lt_iff₀ hT).mp hlt
    linarith
  have hshift : (∑' k : ℤ, (expWeight N (x + (k : ℝ) * Real.log γ))⁻¹) =
      ∑' k : ℤ, (expWeight N (y + (k : ℝ) * Real.log γ))⁻¹ := by
    have h1 := (Equiv.addRight m).tsum_eq (fun k : ℤ ↦ (expWeight N (y + (k : ℝ) * Real.log γ))⁻¹)
    rw [← h1]
    refine tsum_congr fun k ↦ ?_
    have heq : x + (k : ℝ) * Real.log γ = y + ((k + m : ℤ) : ℝ) * Real.log γ := by
      simp only [y, Int.cast_add]; ring
    change (expWeight N (x + (k : ℝ) * Real.log γ))⁻¹ =
      (expWeight N (y + ((k + m : ℤ) : ℝ) * Real.log γ))⁻¹
    rw [heq]
  rw [hshift]
  have hs1 := summable_exp_neg_abs_int (Real.log γ) hT
  have hnat_pos : Summable (fun k : ℤ ↦ if 0 ≤ k then
      Real.exp (-(Real.log γ) * (k : ℝ)) else 0) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun k ↦ ?_) hs1
    split_ifs with hk
    · rw [abs_of_nonneg (by exact_mod_cast hk)]
    · exact (Real.exp_pos _).le
  have hnat_neg : Summable (fun k : ℤ ↦ if k < 0 then
      Real.exp (-(Real.log γ) * (-((k + 1 : ℤ) : ℝ))) else 0) := by
    have hshift2 : Summable (fun k : ℤ ↦ Real.exp (-(Real.log γ) * |((k + 1 : ℤ) : ℝ)|)) :=
      (Equiv.addRight (1 : ℤ)).summable_iff.2 hs1
    refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun k ↦ ?_) hshift2
    split_ifs with hk
    · have hk1 : ((k + 1 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (by omega : k + 1 ≤ 0)
      rw [abs_of_nonpos hk1]
    · exact (Real.exp_pos _).le
  have htight : ∀ k : ℤ, (expWeight N (y + (k : ℝ) * Real.log γ))⁻¹ ≤
      (if 0 ≤ k then Real.exp (-(Real.log γ) * (k : ℝ)) else 0) +
      (if k < 0 then Real.exp (-(Real.log γ) * (-((k + 1 : ℤ) : ℝ))) else 0) := by
    intro k
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h1 : (expWeight N (y + (k : ℝ) * Real.log γ))⁻¹ ≤
        Real.exp (-|y + (k : ℝ) * Real.log γ|) := by
      rw [expWeight_def, ← Real.exp_neg]
      apply Real.exp_le_exp.mpr
      nlinarith [abs_nonneg (y + (k : ℝ) * Real.log γ)]
    by_cases hk : 0 ≤ k
    · have hnot : ¬ k < 0 := not_lt.mpr hk
      simp only [hk, hnot, ↓reduceIte, add_zero]
      have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hpos : 0 ≤ y + (k : ℝ) * Real.log γ := by nlinarith
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      rw [abs_of_nonneg hpos]
      linarith
    · have hlt : k < 0 := lt_of_not_ge hk
      simp only [hk, hlt, ↓reduceIte, zero_add]
      have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      have hneg : y + (k : ℝ) * Real.log γ ≤ 0 := by nlinarith
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      rw [abs_of_nonpos hneg]
      push_cast
      linarith
  have hsum_y := summable_inv_expWeight_shift (γ := γ) N hN y
  have hle_sum := hsum_y.tsum_le_tsum htight (hnat_pos.add hnat_neg)
  rw [hnat_pos.tsum_add hnat_neg] at hle_sum
  have hr_nonneg : 0 ≤ Real.exp (-Real.log γ) := (Real.exp_pos _).le
  have hr_lt : Real.exp (-Real.log γ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hT)
  have hgeom : HasSum (fun n : ℕ ↦ (Real.exp (-Real.log γ)) ^ n) (1 - Real.exp (-Real.log γ))⁻¹ :=
    hasSum_geometric_of_lt_one hr_nonneg hr_lt
  have hval_pos : (∑' k : ℤ, if 0 ≤ k then Real.exp (-(Real.log γ) * (k : ℝ)) else 0) =
      (1 - Real.exp (-Real.log γ))⁻¹ := by
    rw [tsum_int_eq_tsum_nat_add_tsum_neg_succ hnat_pos]
    have hzero : (∑' n : ℕ, if (0 : ℤ) ≤ -(n + 1 : ℕ) then
        Real.exp (-(Real.log γ) * ((-(n + 1 : ℕ) : ℤ) : ℝ)) else 0) = 0 := by
      have hfun : (fun n : ℕ ↦ if (0 : ℤ) ≤ -(n + 1 : ℕ) then
          Real.exp (-(Real.log γ) * ((-(n + 1 : ℕ) : ℤ) : ℝ)) else 0) = fun _ ↦ 0 := by
        ext n
        simp
        omega
      rw [hfun, tsum_zero]
    rw [hzero, add_zero, ← hgeom.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    have hn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
    simp only [hn, ↓reduceIte, Int.cast_natCast, ← Real.exp_nat_mul]
    congr 1; ring
  have hval_neg : (∑' k : ℤ, if k < 0 then
      Real.exp (-(Real.log γ) * (-((k + 1 : ℤ) : ℝ))) else 0) =
      (1 - Real.exp (-Real.log γ))⁻¹ := by
    rw [tsum_int_eq_tsum_nat_add_tsum_neg_succ hnat_neg]
    have hzero : (∑' n : ℕ, if (n : ℤ) < 0 then
        Real.exp (-(Real.log γ) * (-(((n : ℤ) + 1 : ℤ) : ℝ))) else 0) = 0 := by
      have hfun : (fun n : ℕ ↦ if (n : ℤ) < 0 then
          Real.exp (-(Real.log γ) * (-(((n : ℤ) + 1 : ℤ) : ℝ))) else 0) = fun _ ↦ 0 := by
        ext n
        have hn : ¬ (n : ℤ) < 0 := not_lt.mpr (Int.natCast_nonneg n)
        simp [hn]
      rw [hfun, tsum_zero]
    rw [hzero, zero_add, ← hgeom.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    have hn : (-(n + 1 : ℕ) : ℤ) < 0 := by omega
    simp only [hn, ↓reduceIte]
    have hcast : -((-(n + 1 : ℕ) + 1 : ℤ) : ℝ) = (n : ℝ) := by push_cast; ring
    rw [hcast, ← Real.exp_nat_mul]
    congr 1; ring
  rw [hval_pos, hval_neg] at hle_sum
  have hdiv : periodizeGeomConst γ = (1 - Real.exp (-Real.log γ))⁻¹ +
      (1 - Real.exp (-Real.log γ))⁻¹ := by
    rw [periodizeGeomConst]; ring
  linarith

/-- Raw periodization series in logarithmic coordinates:
`(periodizeLogFun γ f) x = ∑' k : ℤ, f.logFun (x + k * Real.log γ)`. -/
def periodizeLogFun (γ : ℝ) (f : ExpSchwartzPosReal) (x : ℝ) : ℂ :=
  ∑' k : ℤ, f.logFun (x + (k : ℝ) * Real.log γ)

omit hγ in
private lemma norm_iteratedDeriv_shift_le_seminorm (f : ExpSchwartzPosReal) (N : ℕ) (x : ℝ)
    (k : ℤ) :
    ‖iteratedDeriv N f.logFun (x + (k : ℝ) * Real.log γ)‖ ≤
      ExpSchwartzPosReal.seminorm 1 N f * (expWeight 1 (x + (k : ℝ) * Real.log γ))⁻¹ := by
  have hw := ExpSchwartzPosReal.le_seminorm 1 N f (x + (k : ℝ) * Real.log γ)
  have hpos : 0 < expWeight 1 (x + (k : ℝ) * Real.log γ) := expWeight_pos 1 _
  calc ‖iteratedDeriv N f.logFun (x + (k : ℝ) * Real.log γ)‖
      = (expWeight 1 (x + (k : ℝ) * Real.log γ) *
          ‖iteratedDeriv N f.logFun (x + (k : ℝ) * Real.log γ)‖) *
          (expWeight 1 (x + (k : ℝ) * Real.log γ))⁻¹ := by
        field_simp [hpos.ne']
    _ ≤ ExpSchwartzPosReal.seminorm 1 N f * (expWeight 1 (x + (k : ℝ) * Real.log γ))⁻¹ := by
        gcongr

lemma summable_iteratedDeriv_shift (f : ExpSchwartzPosReal) (N : ℕ) (x : ℝ) :
    Summable (fun k : ℤ ↦ iteratedDeriv N f.logFun (x + (k : ℝ) * Real.log γ)) :=
  Summable.of_norm_bounded
    ((summable_inv_expWeight_shift (γ := γ) 1 le_rfl x).mul_left
      (ExpSchwartzPosReal.seminorm 1 N f))
    (norm_iteratedDeriv_shift_le_seminorm (γ := γ) f N x)

/-- Uniform bound on the `N`-th derivative series of `periodizeLogFun γ f` on any bounded
interval `[-R, R]`. -/
private lemma norm_iteratedDeriv_shift_le_on_ball (f : ExpSchwartzPosReal) (N : ℕ) (R : ℝ)
    (k : ℤ) {x : ℝ} (hx : |x| ≤ R) :
    ‖iteratedDeriv N (fun y ↦ f.logFun (y + (k : ℝ) * Real.log γ)) x‖ ≤
      (ExpSchwartzPosReal.seminorm 1 N f * Real.exp R) *
        Real.exp (-(Real.log γ) * |(k : ℝ)|) := by
  rw [iteratedDeriv_comp_add_const]
  have h1 := norm_iteratedDeriv_shift_le_seminorm (γ := γ) f N x k
  have h2 : (expWeight 1 (x + (k : ℝ) * Real.log γ))⁻¹ ≤
      Real.exp |x| * Real.exp (-(Real.log γ) * |(k : ℝ)|) := by
    have hb := shift_expWeight_bound (γ := γ) 1 x k
    rw [expWeight_def, ← Real.exp_neg]
    simpa using hb
  have h3 : Real.exp |x| ≤ Real.exp R := Real.exp_le_exp.mpr hx
  calc ‖iteratedDeriv N f.logFun (x + (k : ℝ) * Real.log γ)‖
      ≤ ExpSchwartzPosReal.seminorm 1 N f *
          (Real.exp |x| * Real.exp (-(Real.log γ) * |(k : ℝ)|)) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (apply_nonneg _ _))
    _ ≤ ExpSchwartzPosReal.seminorm 1 N f *
          (Real.exp R * Real.exp (-(Real.log γ) * |(k : ℝ)|)) := by
        gcongr
    _ = (ExpSchwartzPosReal.seminorm 1 N f * Real.exp R) *
          Real.exp (-(Real.log γ) * |(k : ℝ)|) := by
        ring

private lemma hasDerivAt_tsum_iteratedDeriv (f : ExpSchwartzPosReal) (N : ℕ) (x : ℝ) :
    HasDerivAt (fun y ↦ ∑' k : ℤ, iteratedDeriv N f.logFun (y + (k : ℝ) * Real.log γ))
      (∑' k : ℤ, iteratedDeriv (N + 1) f.logFun (x + (k : ℝ) * Real.log γ)) x := by
  have hT : 0 < Real.log γ := Real.log_pos hγ.out
  let R : ℝ := |x| + 1
  have hx_mem : x ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    linarith
  have hu : Summable (fun k : ℤ ↦
      (ExpSchwartzPosReal.seminorm 1 (N + 1) f * Real.exp R) *
        Real.exp (-(Real.log γ) * |(k : ℝ)|)) :=
    (summable_exp_neg_abs_int (Real.log γ) hT).mul_left _
  refine hasDerivAt_tsum_of_isPreconnected (α := ℤ)
    (g := fun (k : ℤ) (y : ℝ) ↦ iteratedDeriv N f.logFun (y + (k : ℝ) * Real.log γ))
    (g' := fun (k : ℤ) (y : ℝ) ↦ iteratedDeriv (N + 1) f.logFun (y + (k : ℝ) * Real.log γ))
    hu Metric.isOpen_ball (convex_ball (0 : ℝ) R).isPreconnected
    (fun k y _ ↦ ?_) (fun k y hy ↦ ?_) hx_mem
    (summable_iteratedDeriv_shift (γ := γ) f N x) hx_mem
  · have hd : HasDerivAt (iteratedDeriv N f.logFun)
        (iteratedDeriv (N + 1) f.logFun (y + (k : ℝ) * Real.log γ))
        (y + (k : ℝ) * Real.log γ) := by
      rw [iteratedDeriv_succ]
      exact ((f.smooth (N + 1)).differentiable_iteratedDeriv N
        (by norm_cast; omega) (y + (k : ℝ) * Real.log γ)).hasDerivAt
    exact hd.comp_add_const y ((k : ℝ) * Real.log γ)
  · have hyR : |y| ≤ R := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
      exact hy.le
    have hbd := norm_iteratedDeriv_shift_le_on_ball (γ := γ) f (N + 1) R k hyR
    rwa [iteratedDeriv_comp_add_const] at hbd

/-- Termwise differentiation of the periodization series to all orders. -/
theorem iteratedDeriv_periodizeLogFun (f : ExpSchwartzPosReal) (N : ℕ) (x : ℝ) :
    iteratedDeriv N (periodizeLogFun γ f) x =
      ∑' k : ℤ, iteratedDeriv N f.logFun (x + (k : ℝ) * Real.log γ) := by
  induction N generalizing x with
  | zero =>
    simp [iteratedDeriv_zero, periodizeLogFun]
  | succ N ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv N (periodizeLogFun γ f) =
        fun y ↦ ∑' k : ℤ, iteratedDeriv N f.logFun (y + (k : ℝ) * Real.log γ) :=
      funext ih
    rw [heq]
    exact (hasDerivAt_tsum_iteratedDeriv (γ := γ) f N x).deriv

/-- The periodized function `periodizeLogFun γ f` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_periodizeLogFun (f : ExpSchwartzPosReal) :
    ContDiff ℝ ∞ (periodizeLogFun γ f) := by
  have hstep : ∀ n : ℕ, ∀ N : ℕ,
      ContDiff ℝ n (fun y ↦ ∑' k : ℤ, iteratedDeriv N f.logFun (y + (k : ℝ) * Real.log γ)) := by
    intro n
    induction n with
    | zero =>
      intro N
      change ContDiff ℝ 0 _
      rw [contDiff_zero]
      exact continuous_iff_continuousAt.2 fun x ↦
        (hasDerivAt_tsum_iteratedDeriv (γ := γ) f N x).continuousAt
    | succ n ih =>
      intro N
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast,
        contDiff_succ_iff_deriv]
      refine ⟨fun x ↦ (hasDerivAt_tsum_iteratedDeriv (γ := γ) f N x).differentiableAt,
        by simp, ?_⟩
      have hderiv_eq :
          deriv (fun y ↦ ∑' k : ℤ, iteratedDeriv N f.logFun (y + (k : ℝ) * Real.log γ)) =
            fun y ↦ ∑' k : ℤ, iteratedDeriv (N + 1) f.logFun (y + (k : ℝ) * Real.log γ) :=
        funext fun x ↦ (hasDerivAt_tsum_iteratedDeriv (γ := γ) f N x).deriv
      rw [hderiv_eq]
      exact ih (N + 1)
  rw [contDiff_infty]
  intro n
  have h0 : (fun y ↦ ∑' k : ℤ, iteratedDeriv 0 f.logFun (y + (k : ℝ) * Real.log γ)) =
      periodizeLogFun γ f := by
    ext y
    simp [periodizeLogFun, iteratedDeriv_zero]
  rw [← h0]
  exact hstep n 0

omit hγ in
/-- Periodicity of `periodizeLogFun γ f` with period `Real.log γ`. -/
theorem periodic_periodizeLogFun (f : ExpSchwartzPosReal) :
    Function.Periodic (periodizeLogFun γ f) (Real.log γ) := by
  intro x
  unfold periodizeLogFun
  have h1 := (Equiv.addRight (1 : ℤ)).tsum_eq
    (fun k : ℤ ↦ f.logFun (x + (k : ℝ) * Real.log γ))
  rw [← h1]
  refine tsum_congr fun k ↦ ?_
  have heq : x + Real.log γ + (k : ℝ) * Real.log γ =
      x + ((k + 1 : ℤ) : ℝ) * Real.log γ := by
    push_cast; ring
  change f.logFun (x + Real.log γ + (k : ℝ) * Real.log γ) =
    f.logFun (x + ((k + 1 : ℤ) : ℝ) * Real.log γ)
  rw [heq]

/-- Uniform seminorm estimate for the periodization operator:
`‖(periodizeLogFun γ f)^{(N)}(x)‖ ≤ periodizeGeomConst γ * ExpSchwartzPosReal.seminorm 1 N f`. -/
theorem norm_iteratedDeriv_periodizeLogFun_le (f : ExpSchwartzPosReal) (N : ℕ) (x : ℝ) :
    ‖iteratedDeriv N (periodizeLogFun γ f) x‖ ≤
      periodizeGeomConst γ * ExpSchwartzPosReal.seminorm 1 N f := by
  rw [iteratedDeriv_periodizeLogFun (γ := γ)]
  have hsum_w := summable_inv_expWeight_shift (γ := γ) 1 le_rfl x
  have hbd := norm_iteratedDeriv_shift_le_seminorm (γ := γ) f N x
  have hsum_norm : Summable (fun k : ℤ ↦
      ‖iteratedDeriv N f.logFun (x + (k : ℝ) * Real.log γ)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd (hsum_w.mul_left _)
  calc ‖∑' k : ℤ, iteratedDeriv N f.logFun (x + (k : ℝ) * Real.log γ)‖
      ≤ ∑' k : ℤ, ‖iteratedDeriv N f.logFun (x + (k : ℝ) * Real.log γ)‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k : ℤ, ExpSchwartzPosReal.seminorm 1 N f *
          (expWeight 1 (x + (k : ℝ) * Real.log γ))⁻¹ :=
        hsum_norm.tsum_le_tsum hbd (hsum_w.mul_left _)
    _ = ExpSchwartzPosReal.seminorm 1 N f *
          ∑' k : ℤ, (expWeight 1 (x + (k : ℝ) * Real.log γ))⁻¹ := tsum_mul_left
    _ ≤ ExpSchwartzPosReal.seminorm 1 N f * periodizeGeomConst γ :=
        mul_le_mul_of_nonneg_left (tsum_inv_expWeight_shift_le (γ := γ) 1 le_rfl x)
          (apply_nonneg _ _)
    _ = periodizeGeomConst γ * ExpSchwartzPosReal.seminorm 1 N f := mul_comm _ _

variable (γ) in
/-- The **periodization operator**
$\Phi_\gamma : \mathcal{S}_E(\mathbb{R}_{>0}) \to_L
\mathcal{D}(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$
given by $(\Phi_\gamma f)(t) = \sum_{k \in \mathbb{Z}} f(\gamma^k t)$. -/
def periodizeCLM : ExpSchwartzPosReal →L[ℂ] SmoothMulCircle γ :=
  let L : ExpSchwartzPosReal →ₗ[ℂ] SmoothMulCircle γ :=
    { toFun := fun f ↦
        { logFun := periodizeLogFun γ f
          smooth' := contDiff_periodizeLogFun (γ := γ) f
          periodic' := periodic_periodizeLogFun (γ := γ) f }
      map_add' := fun f g ↦ by
        ext x
        change (∑' k : ℤ, (f.logFun (x + (k : ℝ) * Real.log γ) +
            g.logFun (x + (k : ℝ) * Real.log γ))) =
          (∑' k : ℤ, f.logFun (x + (k : ℝ) * Real.log γ)) +
            (∑' k : ℤ, g.logFun (x + (k : ℝ) * Real.log γ))
        have hf := summable_iteratedDeriv_shift (γ := γ) f 0 x
        have hg := summable_iteratedDeriv_shift (γ := γ) g 0 x
        simp only [iteratedDeriv_zero] at hf hg
        exact hf.tsum_add hg
      map_smul' := fun c f ↦ by
        ext x
        change (∑' k : ℤ, c * f.logFun (x + (k : ℝ) * Real.log γ)) =
          c * ∑' k : ℤ, f.logFun (x + (k : ℝ) * Real.log γ)
        exact tsum_mul_left }
  { toLinearMap := L
    cont := WithSeminorms.continuous_of_isBounded ExpSchwartzPosReal.withSeminorms
      SmoothMulCircle.withSeminorms L fun N ↦
        ⟨{(1, N)}, ⟨periodizeGeomConst γ, (periodizeGeomConst_pos (γ := γ)).le⟩, fun f ↦ by
          change SmoothMulCircle.seminorm N (L f) ≤
            periodizeGeomConst γ * ({(1, N)} : Finset (ℕ × ℕ)).sup
              ExpSchwartzPosReal.seminormFamily f
          simp only [Finset.sup_singleton, ExpSchwartzPosReal.seminormFamily_apply]
          exact SmoothMulCircle.seminorm_le_bound N (L f) fun x ↦
            norm_iteratedDeriv_periodizeLogFun_le (γ := γ) f N x⟩ }

@[simp, grind =]
lemma logFun_periodizeCLM (f : ExpSchwartzPosReal) (x : ℝ) :
    (periodizeCLM γ f).logFun x = ∑' k : ℤ, f.logFun (x + (k : ℝ) * Real.log γ) := rfl

/-- Multiplicative-variable formula for `periodizeCLM`:
for `t > 0`, `(periodizeCLM γ f).evalPos t = ∑' k : ℤ, f.evalPos (γ ^ k * t)`. -/
theorem periodizeCLM_evalPos (f : ExpSchwartzPosReal) {t : ℝ} (ht : 0 < t) :
    (periodizeCLM γ f).evalPos t = ∑' k : ℤ, f.evalPos (γ ^ k * t) := by
  have hγpos : 0 < γ := zero_lt_one.trans hγ.out
  rw [SmoothMulCircle.evalPos_of_pos _ ht, logFun_periodizeCLM]
  refine tsum_congr fun k ↦ ?_
  have hpos : 0 < γ ^ k * t := mul_pos (zpow_pos hγpos k) ht
  rw [ExpSchwartzPosReal.evalPos_of_pos _ hpos, Real.log_mul (zpow_pos hγpos k).ne' ht.ne',
    Real.log_zpow, add_comm]

/-- Quantitative seminorm bound for `periodizeCLM`:
`p_N(Φ_γ f) ≤ periodizeGeomConst γ * seminorm 1 N f`. -/
theorem seminorm_periodizeCLM_le (N : ℕ) (f : ExpSchwartzPosReal) :
    SmoothMulCircle.seminorm N (periodizeCLM γ f) ≤
      periodizeGeomConst γ * ExpSchwartzPosReal.seminorm 1 N f :=
  SmoothMulCircle.seminorm_le_bound N (periodizeCLM γ f) fun x ↦
    norm_iteratedDeriv_periodizeLogFun_le (γ := γ) f N x

/-- **Euler commutation**: $(t\partial_t)\Phi_\gamma(f) = \Phi_\gamma(t\partial_t f)$ for every
$f \in \mathcal{S}_E(\mathbb{R}_{>0})$. -/
theorem periodizeCLM_eulerDerivCLM (f : ExpSchwartzPosReal) :
    SmoothMulCircle.eulerDerivCLM (periodizeCLM γ f) =
      periodizeCLM γ (ExpSchwartzPosReal.eulerDerivCLM f) := by
  ext x
  change deriv (periodizeLogFun γ f) x =
    ∑' k : ℤ, deriv f.logFun (x + (k : ℝ) * Real.log γ)
  have h1 := iteratedDeriv_periodizeLogFun (γ := γ) f 1 x
  simpa [iteratedDeriv_one] using h1

/-- Iterated Euler commutation:
$(t\partial_t)^k \Phi_\gamma(f) = \Phi_\gamma((t\partial_t)^k f)$. -/
theorem periodizeCLM_iterate_eulerDerivCLM (k : ℕ) (f : ExpSchwartzPosReal) :
    SmoothMulCircle.eulerDerivCLM^[k] (periodizeCLM γ f) =
      periodizeCLM γ (ExpSchwartzPosReal.eulerDerivCLM^[k] f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      periodizeCLM_eulerDerivCLM]

/-- Multiplicative invariance of `periodizeCLM` under $\gamma$-shifts. -/
theorem periodizeCLM_logShiftCLM (f : ExpSchwartzPosReal) :
    periodizeCLM γ (ExpSchwartzPosReal.logShiftCLM (Real.log γ) f) = periodizeCLM γ f := by
  ext x
  change (∑' k : ℤ, f.logFun (x + (k : ℝ) * Real.log γ + Real.log γ)) =
    ∑' k : ℤ, f.logFun (x + (k : ℝ) * Real.log γ)
  have hper := periodic_periodizeLogFun (γ := γ) f x
  unfold periodizeLogFun at hper
  refine (tsum_congr fun k ↦ ?_).trans hper
  congr 1; ring

/-! ### Smooth compactly supported bump partition of unity and continuous linear section -/

section BumpSection

variable (γ) in
/-- Smooth real bump function in logarithmic coordinates centered at `Real.log γ / 2` with inner
radius `Real.log γ / 2` (so it equals `1` on `[0, Real.log γ]`) and outer radius `Real.log γ`
(so its support is `(-Real.log γ / 2, 3 * Real.log γ / 2)`). -/
def periodizeBump : ContDiffBump (Real.log γ / 2) where
  rIn := Real.log γ / 2
  rOut := Real.log γ
  rIn_pos := half_pos (Real.log_pos hγ.out)
  rIn_lt_rOut := half_lt_self (Real.log_pos hγ.out)

private lemma periodizeBump_eq_one_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc 0 (Real.log γ)) :
    periodizeBump γ x = 1 := by
  refine (periodizeBump γ).one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  change -(Real.log γ / 2) ≤ x - Real.log γ / 2 ∧ x - Real.log γ / 2 ≤ Real.log γ / 2
  constructor <;> linarith [hx.1, hx.2]

variable (γ) in
/-- The real bump function `u` viewed as an element of `ExpSchwartzPosReal`. -/
def periodizeBumpExpSchwartz : ExpSchwartzPosReal :=
  ExpSchwartzPosReal.ofCompactSupport
    (fun x ↦ (periodizeBump γ x : ℂ))
    (Complex.ofRealCLM.contDiff.comp (periodizeBump γ).contDiff)
    ((periodizeBump γ).hasCompactSupport.comp_left Complex.ofReal_zero)

variable (γ) in
/-- The periodized bump sum $u_0(x) = \sum_{k \in \mathbb{Z}} u(x + k \log \gamma)$ as a real
function on $\mathbb{R}$. -/
def periodizeBumpSum (x : ℝ) : ℝ :=
  ∑' k : ℤ, periodizeBump γ (x + (k : ℝ) * Real.log γ)

private lemma summable_periodizeBump_shift (x : ℝ) :
    Summable (fun k : ℤ ↦ periodizeBump γ (x + (k : ℝ) * Real.log γ)) := by
  have hT : 0 < Real.log γ := Real.log_pos hγ.out
  refine summable_of_ne_finset_zero (s := Finset.Icc (⌊(-Real.log γ - x) / Real.log γ⌋ - 1)
      (⌈(2 * Real.log γ - x) / Real.log γ⌉ + 1)) fun k hk ↦ ?_
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  refine (periodizeBump γ).zero_of_le_dist ?_
  change Real.log γ ≤ dist (x + (k : ℝ) * Real.log γ) (Real.log γ / 2)
  rw [Real.dist_eq]
  rcases hk with hlow | hhigh
  · have h1 : (k : ℝ) < (-Real.log γ - x) / Real.log γ := by
      have hfl : (⌊(-Real.log γ - x) / Real.log γ⌋ : ℝ) ≤ (-Real.log γ - x) / Real.log γ :=
        Int.floor_le _
      have hk' : (k : ℝ) ≤ (⌊(-Real.log γ - x) / Real.log γ⌋ : ℝ) - 1 := by
        have : k ≤ ⌊(-Real.log γ - x) / Real.log γ⌋ - 1 := by omega
        exact_mod_cast this
      linarith
    have hmul : (k : ℝ) * Real.log γ < -Real.log γ - x := (lt_div_iff₀ hT).mp h1
    rw [abs_of_neg (by linarith)]
    linarith
  · have h1 : (2 * Real.log γ - x) / Real.log γ < (k : ℝ) := by
      have hcl : (2 * Real.log γ - x) / Real.log γ ≤ (⌈(2 * Real.log γ - x) / Real.log γ⌉ : ℝ) :=
        Int.le_ceil _
      have hk' : (⌈(2 * Real.log γ - x) / Real.log γ⌉ : ℝ) + 1 ≤ (k : ℝ) := by
        have : ⌈(2 * Real.log γ - x) / Real.log γ⌉ + 1 ≤ k := by omega
        exact_mod_cast this
      linarith
    have hmul : 2 * Real.log γ - x < (k : ℝ) * Real.log γ := (div_lt_iff₀ hT).mp h1
    rw [abs_of_nonneg (by linarith)]
    linarith

lemma one_le_periodizeBumpSum (x : ℝ) : 1 ≤ periodizeBumpSum γ x := by
  have hT : 0 < Real.log γ := Real.log_pos hγ.out
  let m : ℤ := -⌊x / Real.log γ⌋
  have hmem : x + (m : ℝ) * Real.log γ ∈ Set.Icc 0 (Real.log γ) := by
    have hfl : (⌊x / Real.log γ⌋ : ℝ) ≤ x / Real.log γ := Int.floor_le _
    have hlt : x / Real.log γ < (⌊x / Real.log γ⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have h1 : (⌊x / Real.log γ⌋ : ℝ) * Real.log γ ≤ x := (le_div_iff₀ hT).mp hfl
    have h2 : x < ((⌊x / Real.log γ⌋ : ℝ) + 1) * Real.log γ := (div_lt_iff₀ hT).mp hlt
    simp only [m, Int.cast_neg, neg_mul, Set.mem_Icc]
    constructor <;> linarith
  have hm_one : periodizeBump γ (x + (m : ℝ) * Real.log γ) = 1 :=
    periodizeBump_eq_one_of_mem_Icc (γ := γ) hmem
  have hle : periodizeBump γ (x + (m : ℝ) * Real.log γ) ≤
      periodizeBumpSum γ x :=
    (summable_periodizeBump_shift (γ := γ) x).le_tsum m fun k _ ↦ (periodizeBump γ).nonneg
  linarith

lemma periodizeBumpSum_pos (x : ℝ) : 0 < periodizeBumpSum γ x :=
  zero_lt_one.trans_le (one_le_periodizeBumpSum (γ := γ) x)

lemma ofReal_periodizeBumpSum (x : ℝ) :
    (periodizeBumpSum γ x : ℂ) = (periodizeCLM γ (periodizeBumpExpSchwartz γ)).logFun x := by
  rw [periodizeBumpSum, logFun_periodizeCLM]
  change ((∑' k : ℤ, periodizeBump γ (x + (k : ℝ) * Real.log γ) : ℝ) : ℂ) =
    ∑' k : ℤ, (periodizeBump γ (x + (k : ℝ) * Real.log γ) : ℂ)
  exact Complex.ofRealCLM.map_tsum (summable_periodizeBump_shift (γ := γ) x)

lemma contDiff_periodizeBumpSum : ContDiff ℝ ∞ (periodizeBumpSum γ) := by
  have hre : periodizeBumpSum γ = fun x ↦
      ((periodizeCLM γ (periodizeBumpExpSchwartz γ)).logFun x).re := by
    ext x
    rw [← ofReal_periodizeBumpSum (γ := γ) x, Complex.ofReal_re]
  rw [hre]
  exact Complex.reCLM.contDiff.comp (periodizeCLM γ (periodizeBumpExpSchwartz γ)).smooth'

lemma periodic_periodizeBumpSum : Function.Periodic (periodizeBumpSum γ) (Real.log γ) := by
  intro x
  have h1 : (periodizeBumpSum γ (x + Real.log γ) : ℂ) = (periodizeBumpSum γ x : ℂ) := by
    rw [ofReal_periodizeBumpSum, ofReal_periodizeBumpSum]
    exact (periodizeCLM γ (periodizeBumpExpSchwartz γ)).periodic' x
  exact Complex.ofReal_injective h1

variable (γ) in
/-- The normalized smooth compactly supported partition-of-unity weight `w(x) = u(x) / u_0(x)`
in logarithmic coordinates, satisfying `∑' k : ℤ, w(x + k * log γ) = 1` for all `x ∈ ℝ`. -/
def periodizeWeight (x : ℝ) : ℂ :=
  ((periodizeBump γ x / periodizeBumpSum γ x : ℝ) : ℂ)

lemma contDiff_periodizeWeight : ContDiff ℝ ∞ (periodizeWeight γ) :=
  Complex.ofRealCLM.contDiff.comp
    ((periodizeBump γ).contDiff.div (contDiff_periodizeBumpSum (γ := γ))
      fun x ↦ (periodizeBumpSum_pos (γ := γ) x).ne')

lemma hasCompactSupport_periodizeWeight : HasCompactSupport (periodizeWeight γ) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (periodizeBump γ).hasCompactSupport.isCompact fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  have hne : periodizeBump γ x ≠ 0 := by
    intro h0
    apply hx
    simp [periodizeWeight, h0]
  exact subset_tsupport _ hne

variable (γ) in
/-- The normalized partition-of-unity weight `w = u / u_0` as an element of `ExpSchwartzPosReal`. -/
def periodizeWeightExpSchwartz : ExpSchwartzPosReal :=
  ExpSchwartzPosReal.ofCompactSupport (periodizeWeight γ)
    (contDiff_periodizeWeight (γ := γ))
    (hasCompactSupport_periodizeWeight (γ := γ))

/-- Partition-of-unity identity: `∑' k : ℤ, periodizeWeight γ (x + k * log γ) = 1`. -/
theorem tsum_periodizeWeight_eq_one (x : ℝ) :
    ∑' k : ℤ, periodizeWeight γ (x + (k : ℝ) * Real.log γ) = 1 := by
  have hper (k : ℤ) : periodizeBumpSum γ (x + (k : ℝ) * Real.log γ) = periodizeBumpSum γ x := by
    have hp := (periodic_periodizeBumpSum (γ := γ)).zsmul k x
    simpa [zsmul_eq_mul] using hp
  have hrew : (fun k : ℤ ↦ periodizeWeight γ (x + (k : ℝ) * Real.log γ)) =
      fun k : ℤ ↦ ((periodizeBumpSum γ x : ℂ)⁻¹) *
        (periodizeBump γ (x + (k : ℝ) * Real.log γ) : ℂ) := by
    ext k
    simp only [periodizeWeight, hper k, div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv]
  rw [hrew, tsum_mul_left]
  have hsum : (∑' k : ℤ, (periodizeBump γ (x + (k : ℝ) * Real.log γ) : ℂ)) =
      (periodizeBumpSum γ x : ℂ) := by
    rw [ofReal_periodizeBumpSum (γ := γ) x, logFun_periodizeCLM]
    rfl
  rw [hsum]
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (periodizeBumpSum_pos (γ := γ) x).ne')

variable (γ) in
/-- The continuous linear right inverse (section)
$s_\gamma : \mathcal{D}(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}}) \to_L \mathcal{S}_E(\mathbb{R}_{>0})$
defined by $(s_\gamma \phi)(t) = \phi(t) \cdot (u / u_0)(\log t)$. -/
def periodizeSectionCLM :
    SmoothMulCircle γ →L[ℂ] ExpSchwartzPosReal :=
  let w : ExpSchwartzPosReal := periodizeWeightExpSchwartz γ
  let L : SmoothMulCircle γ →ₗ[ℂ] ExpSchwartzPosReal :=
    { toFun := fun φ ↦
        ExpSchwartzPosReal.ofCompactSupport
          (fun x ↦ φ.logFun x * w.logFun x)
          (φ.smooth'.mul w.smooth')
          ((hasCompactSupport_periodizeWeight (γ := γ)).mul_left)
      map_add' := fun φ ψ ↦ by
        ext x
        change (φ.logFun x + ψ.logFun x) * w.logFun x =
          φ.logFun x * w.logFun x + ψ.logFun x * w.logFun x
        ring
      map_smul' := fun c φ ↦ by
        ext x
        change (c * φ.logFun x) * w.logFun x = c * (φ.logFun x * w.logFun x)
        ring }
  { toLinearMap := L
    cont := WithSeminorms.continuous_of_isBounded SmoothMulCircle.withSeminorms
      ExpSchwartzPosReal.withSeminorms L fun ⟨N, k⟩ ↦ by
        let s : Finset ℕ := Finset.range (k + 1)
        let C : ℝ := ∑ j ∈ s, (k.choose j : ℝ) * ExpSchwartzPosReal.seminorm N (k - j) w
        have hC0 : 0 ≤ C :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)
        refine ⟨s, ⟨C, hC0⟩, fun φ ↦ ?_⟩
        change ExpSchwartzPosReal.seminorm N k (L φ) ≤
          C * s.sup (SmoothMulCircle.seminormFamily (γ := γ)) φ
        refine ExpSchwartzPosReal.seminorm_le_bound N k (L φ)
          (mul_nonneg hC0 (apply_nonneg _ _)) fun x ↦ ?_
        have hleib : iteratedDeriv k (fun y ↦ φ.logFun y * w.logFun y) x =
            ∑ j ∈ s, (k.choose j : ℂ) * iteratedDeriv j φ.logFun x *
              iteratedDeriv (k - j) w.logFun x := by
          have hmul := iteratedDeriv_mul ((φ.smooth k).contDiffAt (x := x))
            ((w.smooth k).contDiffAt (x := x))
          change iteratedDeriv k (φ.logFun * w.logFun) x = _
          rw [hmul]
        change expWeight N x * ‖iteratedDeriv k (fun y ↦ φ.logFun y * w.logFun y) x‖ ≤ _
        rw [hleib]
        calc expWeight N x *
              ‖∑ j ∈ s, (k.choose j : ℂ) * iteratedDeriv j φ.logFun x *
                iteratedDeriv (k - j) w.logFun x‖
            ≤ expWeight N x * ∑ j ∈ s, ‖(k.choose j : ℂ) * iteratedDeriv j φ.logFun x *
                iteratedDeriv (k - j) w.logFun x‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (expWeight_pos N x).le
          _ = ∑ j ∈ s, expWeight N x * ‖(k.choose j : ℂ) * iteratedDeriv j φ.logFun x *
                iteratedDeriv (k - j) w.logFun x‖ := Finset.mul_sum _ _ _
          _ ≤ ∑ j ∈ s, ((k.choose j : ℝ) * ExpSchwartzPosReal.seminorm N (k - j) w) *
                (s.sup (SmoothMulCircle.seminormFamily (γ := γ)) φ) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hsem_j : SmoothMulCircle.seminorm j φ ≤
                  s.sup (SmoothMulCircle.seminormFamily (γ := γ)) φ :=
                Seminorm.le_def.1
                  (Finset.le_sup (f := SmoothMulCircle.seminormFamily (γ := γ)) hj) φ
              have hphi : ‖iteratedDeriv j φ.logFun x‖ ≤
                  s.sup (SmoothMulCircle.seminormFamily (γ := γ)) φ :=
                (SmoothMulCircle.le_seminorm j φ x).trans hsem_j
              have hw_j : expWeight N x * ‖iteratedDeriv (k - j) w.logFun x‖ ≤
                  ExpSchwartzPosReal.seminorm N (k - j) w :=
                ExpSchwartzPosReal.le_seminorm N (k - j) w x
              rw [norm_mul, norm_mul, Complex.norm_natCast]
              calc expWeight N x * ((k.choose j : ℝ) * ‖iteratedDeriv j φ.logFun x‖ *
                    ‖iteratedDeriv (k - j) w.logFun x‖)
                  = (k.choose j : ℝ) * (expWeight N x * ‖iteratedDeriv (k - j) w.logFun x‖) *
                      ‖iteratedDeriv j φ.logFun x‖ := by ring
                _ ≤ (k.choose j : ℝ) * ExpSchwartzPosReal.seminorm N (k - j) w *
                      (s.sup (SmoothMulCircle.seminormFamily (γ := γ)) φ) := by
                    gcongr
          _ = C * s.sup (SmoothMulCircle.seminormFamily (γ := γ)) φ := by
              rw [Finset.sum_mul] }

@[simp, grind =]
lemma logFun_periodizeSectionCLM (φ : SmoothMulCircle γ) (x : ℝ) :
    (periodizeSectionCLM γ φ).logFun x = φ.logFun x * periodizeWeight γ x := rfl

/-- Right-inverse identity: $\Phi_\gamma(s_\gamma(\phi)) = \phi$ for every
$\phi \in \mathcal{D}(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$. -/
theorem periodizeCLM_sectionCLM (φ : SmoothMulCircle γ) :
    periodizeCLM γ (periodizeSectionCLM γ φ) = φ := by
  ext x
  rw [logFun_periodizeCLM]
  have hper (k : ℤ) : φ.logFun (x + (k : ℝ) * Real.log γ) = φ.logFun x := by
    have hp := φ.periodic'.zsmul k x
    simpa [zsmul_eq_mul] using hp
  have hrew : (fun k : ℤ ↦ (periodizeSectionCLM γ φ).logFun (x + (k : ℝ) * Real.log γ)) =
      fun k : ℤ ↦ φ.logFun x * periodizeWeight γ (x + (k : ℝ) * Real.log γ) := by
    ext k
    rw [logFun_periodizeSectionCLM, hper k]
  rw [hrew, tsum_mul_left, tsum_periodizeWeight_eq_one (γ := γ) x, mul_one]

/-- Operator-composition form of the right-inverse identity:
$\Phi_\gamma \circ s_\gamma = \mathrm{id}$. -/
theorem periodizeCLM_comp_sectionCLM :
    (periodizeCLM γ).comp (periodizeSectionCLM γ) =
      ContinuousLinearMap.id ℂ (SmoothMulCircle γ) := by
  ext1 φ
  exact periodizeCLM_sectionCLM (γ := γ) φ

/-- The periodization operator $\Phi_\gamma$ is surjective. -/
theorem surjective_periodizeCLM : Function.Surjective (periodizeCLM γ) :=
  fun φ ↦ ⟨periodizeSectionCLM γ φ, periodizeCLM_sectionCLM (γ := γ) φ⟩

/-- The periodization operator $\Phi_\gamma$ is an open map (hence a topological quotient map). -/
theorem isOpenMap_periodizeCLM : IsOpenMap (periodizeCLM γ) := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro φ ⟨f, hfU, rfl⟩
  have hcont : Continuous (fun ψ : SmoothMulCircle γ ↦
      f + periodizeSectionCLM γ (ψ - periodizeCLM γ f)) :=
    continuous_const.add
      ((periodizeSectionCLM γ).continuous.comp (continuous_id.sub continuous_const))
  have h0 : f + periodizeSectionCLM γ (periodizeCLM γ f - periodizeCLM γ f) ∈ U := by
    simpa using hfU
  have hnhds : (fun ψ : SmoothMulCircle γ ↦
      f + periodizeSectionCLM γ (ψ - periodizeCLM γ f)) ⁻¹' U ∈ 𝓝 (periodizeCLM γ f) :=
    hcont.continuousAt.preimage_mem_nhds (hU.mem_nhds h0)
  refine Filter.mem_of_superset hnhds fun ψ hψ ↦ ?_
  refine ⟨f + periodizeSectionCLM γ (ψ - periodizeCLM γ f), hψ, ?_⟩
  rw [map_add, periodizeCLM_sectionCLM, add_sub_cancel]

end BumpSection

/-! ### Strong dual transpose $\Phi_\gamma'$ and equicontinuity reflection -/

section DualTranspose

variable (γ) in
/-- The continuous dual transpose
$\Phi_\gamma' : \mathcal{D}(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})'_\beta
\to_L \mathcal{S}_E(\mathbb{R}_{>0})'_\beta$
defined by $\Phi_\gamma'(u) = u \circ \Phi_\gamma$. -/
def periodizeDualCLM :
    StrongDual ℂ (SmoothMulCircle γ) →L[ℂ] StrongDual ℂ ExpSchwartzPosReal :=
  ContinuousLinearMap.precomp ℂ (periodizeCLM γ)

@[simp, grind =]
lemma periodizeDualCLM_apply (u : StrongDual ℂ (SmoothMulCircle γ)) (f : ExpSchwartzPosReal) :
    periodizeDualCLM γ u f = u (periodizeCLM γ f) := rfl

/-- The dual transpose $\Phi_\gamma'$ is injective (since $\Phi_\gamma$ is surjective). -/
theorem injective_periodizeDualCLM : Function.Injective (periodizeDualCLM γ) := by
  intro u v huv
  ext φ
  obtain ⟨f, rfl⟩ := surjective_periodizeCLM (γ := γ) φ
  exact congrArg (fun w : StrongDual ℂ ExpSchwartzPosReal ↦ w f) huv

variable (γ) in
/-- Continuous left inverse of $\Phi_\gamma'$ induced by the section $s_\gamma$:
$(s_\gamma' \circ \Phi_\gamma')(u) = u$. -/
def periodizeSectionDualCLM :
    StrongDual ℂ ExpSchwartzPosReal →L[ℂ] StrongDual ℂ (SmoothMulCircle γ) :=
  ContinuousLinearMap.precomp ℂ (periodizeSectionCLM γ)

@[simp, grind =]
lemma periodizeSectionDualCLM_apply (v : StrongDual ℂ ExpSchwartzPosReal)
    (φ : SmoothMulCircle γ) :
    periodizeSectionDualCLM γ v φ = v (periodizeSectionCLM γ φ) := rfl

/-- Left-inverse identity on the strong dual: $s_\gamma'(\Phi_\gamma'(u)) = u$. -/
theorem periodizeSectionDualCLM_periodizeDualCLM (u : StrongDual ℂ (SmoothMulCircle γ)) :
    periodizeSectionDualCLM γ (periodizeDualCLM γ u) = u := by
  ext φ
  simp [periodizeCLM_sectionCLM]

/-- **Equicontinuity and strong-boundedness reflection via barrelledness**:
if a subset $B \subseteq \mathcal{D}(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})'_\beta$ is weakly
bounded (i.e. pointwise bounded on $\mathcal{D}(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$), then
$\Phi_\gamma'(B)$ is uniformly equicontinuous on $\mathcal{S}_E(\mathbb{R}_{>0})$, $B$ is
uniformly equicontinuous on $\mathcal{D}(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$, and both
$\Phi_\gamma'(B)$ and $B$ are strongly bounded (von Neumann bounded in the strong dual). -/
theorem uniformEquicontinuous_and_isVonNBounded_of_pointwise_bounded
    {ι : Type*} (u : ι → StrongDual ℂ (SmoothMulCircle γ))
    (hpt : ∀ φ : SmoothMulCircle γ, Bornology.IsVonNBounded ℂ (Set.range fun i ↦ u i φ)) :
    UniformEquicontinuous (fun i ↦ (periodizeDualCLM γ (u i) : ExpSchwartzPosReal → ℂ)) ∧
      UniformEquicontinuous (fun i ↦ (u i : SmoothMulCircle γ → ℂ)) ∧
      Bornology.IsVonNBounded ℂ (Set.range fun i ↦ periodizeDualCLM γ (u i)) ∧
      Bornology.IsVonNBounded ℂ (Set.range u) := by
  have hequi_img : UniformEquicontinuous
      (fun i ↦ (periodizeDualCLM γ (u i) : ExpSchwartzPosReal → ℂ)) :=
    PolynormableSpace.banach_steinhaus (𝓕 := fun i ↦ periodizeDualCLM γ (u i)) fun f ↦
      hpt (periodizeCLM γ f)
  have hequi_u : UniformEquicontinuous (fun i ↦ (u i : SmoothMulCircle γ → ℂ)) :=
    PolynormableSpace.banach_steinhaus (𝓕 := u) hpt
  have hbd_img : Bornology.IsVonNBounded ℂ (Set.range fun i ↦ periodizeDualCLM γ (u i)) := by
    rw [ContinuousLinearMap.isVonNBounded_iff]
    intro S hS
    have hbdd_iSup : BddAbove (Set.range fun i : ι ↦ (normSeminorm ℂ ℂ).comp
        (periodizeDualCLM γ (u i)).toLinearMap) := by
      have h := ((norm_withSeminorms ℂ ℂ).uniformEquicontinuous_iff_bddAbove_and_continuous_iSup
        (fun i ↦ (periodizeDualCLM γ (u i)).toLinearMap)).1 hequi_img ()
      exact h.1
    have hcont_iSup : Continuous (⇑(⨆ i : ι, (normSeminorm ℂ ℂ).comp
        (periodizeDualCLM γ (u i)).toLinearMap)) := by
      have hcont := Seminorm.continuous_iSup
        (p := fun i : ι ↦ (normSeminorm ℂ ℂ).comp (periodizeDualCLM γ (u i)).toLinearMap)
        (fun i ↦ continuous_norm.comp (periodizeDualCLM γ (u i)).continuous) hbdd_iSup
      rwa [Seminorm.coe_iSup_eq hbdd_iSup]
    obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous ExpSchwartzPosReal.withSeminorms
      (⨆ i : ι, (normSeminorm ℂ ℂ).comp (periodizeDualCLM γ (u i)).toLinearMap) hcont_iSup
    obtain ⟨M, hMpos, hM⟩ :=
      (ExpSchwartzPosReal.withSeminorms.isVonNBounded_iff_finset_seminorm_bounded.1 hS) s
    rw [NormedSpace.isVonNBounded_iff']
    refine ⟨(C : ℝ) * M, ?_⟩
    rintro _ ⟨w, ⟨i, rfl⟩, f, hfS, rfl⟩
    have hle1 : ‖periodizeDualCLM γ (u i) f‖ ≤
        (⨆ j : ι, (normSeminorm ℂ ℂ).comp (periodizeDualCLM γ (u j)).toLinearMap) f := by
      change ((normSeminorm ℂ ℂ).comp (periodizeDualCLM γ (u i)).toLinearMap) f ≤ _
      rw [Seminorm.iSup_apply hbdd_iSup]
      exact le_ciSup ((Seminorm.bddAbove_range_iff.1 hbdd_iSup) f) i
    have hle2 : (⨆ j : ι, (normSeminorm ℂ ℂ).comp (periodizeDualCLM γ (u j)).toLinearMap) f ≤
        (C : ℝ) * (s.sup ExpSchwartzPosReal.seminormFamily) f := hC f
    have hle3 : (s.sup ExpSchwartzPosReal.seminormFamily) f ≤ M := (hM f hfS).le
    calc ‖periodizeDualCLM γ (u i) f‖
        ≤ (C : ℝ) * (s.sup ExpSchwartzPosReal.seminormFamily) f := hle1.trans hle2
      _ ≤ (C : ℝ) * M := mul_le_mul_of_nonneg_left hle3 C.coe_nonneg
  have hbd_u : Bornology.IsVonNBounded ℂ (Set.range u) := by
    have himg := hbd_img.image (periodizeSectionDualCLM γ)
    have heq : (periodizeSectionDualCLM γ) '' (Set.range fun i ↦ periodizeDualCLM γ (u i)) =
        Set.range u := by
      ext v
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, (periodizeSectionDualCLM_periodizeDualCLM (γ := γ) (u i)).symm⟩
      · rintro ⟨i, rfl⟩
        exact ⟨periodizeDualCLM γ (u i), ⟨i, rfl⟩,
          periodizeSectionDualCLM_periodizeDualCLM (γ := γ) (u i)⟩
    rwa [heq] at himg
  exact ⟨hequi_img, hequi_u, hbd_img, hbd_u⟩

end DualTranspose

end Periodization

end PeriodicSchauder
